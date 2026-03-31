#include <bits/stdc++.h>
using namespace std;

// We represent a term a * x^b * sin^c x * cos^d x
struct Term {
    long long a; int b,c,d;
};

struct Poly {
    vector<Term> v;
    void simplify(){
        // remove zero coeffs and merge like terms; sort by (b desc, c desc, d desc)
        vector<Term> t;
        for(auto &e: v) if(e.a!=0) t.push_back(e);
        sort(t.begin(), t.end(), [](const Term&x,const Term&y){
            if(x.b!=y.b) return x.b>y.b; if(x.c!=y.c) return x.c>y.c; return x.d>y.d;});
        vector<Term> res; res.reserve(t.size());
        for(auto &e: t){
            if(!res.empty() && res.back().b==e.b && res.back().c==e.c && res.back().d==e.d){
                res.back().a += e.a;
                if(res.back().a==0) res.pop_back();
            }else res.push_back(e);
        }
        v.swap(res);
    }
    static Poly add(const Poly&a,const Poly&b){ Poly r; r.v=a.v; r.v.insert(r.v.end(), b.v.begin(), b.v.end()); r.simplify(); return r; }
    static Poly sub(const Poly&a,const Poly&b){ Poly r; r.v=a.v; for(auto &e:b.v){ r.v.push_back({-e.a,e.b,e.c,e.d}); } r.simplify(); return r; }
    static Poly mul(const Poly&a,const Poly&b){ Poly r; r.v.reserve((size_t)a.v.size()*b.v.size());
        for(const auto &x:a.v) for(const auto &y:b.v){ r.v.push_back({x.a*y.a, x.b+y.b, x.c+y.c, x.d+y.d}); }
        r.simplify(); return r; }
};

struct Frac {
    Poly p,q; // p/q
    static Frac fromInt(long long x){ Frac f; f.p.v.push_back({x,0,0,0}); f.q.v.push_back({1,0,0,0}); return f; }
    static Frac fromTerm(const Term&t){ Frac f; f.p.v.push_back(t); f.q.v.push_back({1,0,0,0}); return f; }
};

static Poly derivate_poly(const Poly& P){
    Poly res; // derivative term-by-term using product rule expanded
    for(const auto &t: P.v){
        // a*x^b*sin^c*cos^d
        // derivative = a*b*x^{b-1}*sin^c*cos^d + a*c*x^b*sin^{c-1}*cos^{d+1} + a*d*x^b*sin^{c+1}*cos^{d-1}*(-1)
        if(t.b>0){ res.v.push_back({t.a * t.b, t.b-1, t.c, t.d}); }
        if(t.c>0){ res.v.push_back({t.a * t.c, t.b, t.c-1, t.d+1}); }
        if(t.d>0){ res.v.push_back({-t.a * t.d, t.b, t.c+1, t.d-1}); }
    }
    res.simplify();
    return res;
}

static Frac add(const Frac&a,const Frac&b){ Frac r; r.p = Poly::add( Poly::mul(a.p,b.q), Poly::mul(b.p,a.q)); r.q = Poly::mul(a.q,b.q); return r; }
static Frac subf(const Frac&a,const Frac&b){ Frac r; r.p = Poly::sub( Poly::mul(a.p,b.q), Poly::mul(b.p,a.q)); r.q = Poly::mul(a.q,b.q); return r; }
static Frac mulf(const Frac&a,const Frac&b){ Frac r; r.p = Poly::mul(a.p,b.p); r.q = Poly::mul(a.q,b.q); return r; }
static Frac divf(const Frac&a,const Frac&b){ Frac r; r.p = Poly::mul(a.p,b.q); r.q = Poly::mul(a.q,b.p); return r; }
static Frac derivate_frac(const Frac&f){ Frac r; Poly p1 = derivate_poly(f.p); Poly q1 = derivate_poly(f.q); r.p = Poly::sub( Poly::mul(p1, f.q), Poly::mul(q1, f.p)); r.q = Poly::mul(f.q, f.q); return r; }

// formatting
static void print_poly(const Poly& P, ostream& os){
    if(P.v.empty()){ os<<"0"; return; }
    for(size_t i=0;i<P.v.size();++i){
        const auto &t = P.v[i];
        long long a=t.a; int b=t.b,c=t.c,d=t.d;
        // sign and coefficient
        if(i==0){
            if(b||c||d){
                if(llabs(a)==1){ if(a<0) os<<"-"; }
                else os<<a;
            }else{
                os<<a; // constant term prints full number
            }
        }else{
            if(a>0) os<<"+"; else os<<"-";
            long long aa = llabs(a);
            if(!(aa==1 && (b||c||d))) os<<aa;
        }
        // variables
        if(b||c||d){
            // x
            if(b>0){ os<<"x"; if(b>1) os<<"^"<<b; }
            // sin^k x as 'sin^kx'
            if(c>0){ os<<"sin"; if(c>1) os<<"^"<<c; os<<"x"; }
            // cos^k x as 'cos^kx'
            if(d>0){ os<<"cos"; if(d>1) os<<"^"<<d; os<<"x"; }
        }
    }
}

static void print_frac(const Frac& f, ostream& os){
    // special cases
    if(f.p.v.empty()){ os<<"0"; return; }
    if(f.q.v.size()==1 && f.q.v[0].a==1 && f.q.v[0].b==0 && f.q.v[0].c==0 && f.q.v[0].d==0){
        print_poly(f.p, os); return; }
    auto need_paren = [](const Poly& P){ return P.v.size()>1; };
    if(need_paren(f.p)) os<<"("; print_poly(f.p, os); if(need_paren(f.p)) os<<")"; os<<"/"; if(need_paren(f.q)) os<<"("; print_poly(f.q, os); if(need_paren(f.q)) os<<")";
}

// Parser
static string S; static int N;

static long long parse_number(int l,int r){ // from s[l:r), return +-1 if no digits
    bool neg=false; int i=l; if(i<r && S[i]=='-'){ neg=true; i++; }
    long long val=0; bool has=false; for(; i<r && isdigit((unsigned char)S[i]); ++i){ has=true; val=val*10+(S[i]-'0'); }
    if(!has) return neg?-1:1; return neg?-val:val;
}

static Term parse_term(int l,int r){
    // pattern like ax^b sin^c x cos^d x but no spaces in input per spec, and tokens are 'x', 'sinx', 'cosx'
    long long a = parse_number(l,r);
    int b=0,c=0,d=0;
    for(int i=l;i<r;){
        if(S[i]=='-') { i++; while(i<r && isdigit((unsigned char)S[i])) i++; continue; }
        if(isdigit((unsigned char)S[i])){ while(i<r && isdigit((unsigned char)S[i])) i++; continue; }
        if(S.compare(i,3,"sin")==0){ // must be sinx or sin^k x, but input merges as 'sinx' or 'sin^kx'
            // Expect 'sinx' optionally with ^k before x
            int p=i+3; int pow=1; if(p<r && S[p]=='^'){ p++; int st=p; while(p<r && isdigit((unsigned char)S[p])) p++; pow=stoi(S.substr(st,p-st)); }
            if(p<r && S[p]=='x') p++; c+=pow; i=p; continue;
        }
        if(S.compare(i,3,"cos")==0){ int p=i+3; int pow=1; if(p<r && S[p]=='^'){ p++; int st=p; while(p<r && isdigit((unsigned char)S[p])) p++; pow=stoi(S.substr(st,p-st)); }
            if(p<r && S[p]=='x') p++; d+=pow; i=p; continue; }
        if(S[i]=='x'){
            int p=i+1; int pow=1; if(p<r && S[p]=='^'){ p++; int st=p; while(p<r && isdigit((unsigned char)S[p])) p++; pow=stoi(S.substr(st,p-st)); }
            b+=pow; i=p; continue; }
        // otherwise impossible
        i++;
    }
    return Term{a,b,c,d};
}

static Frac parse_expr(int l,int r);

static int find_outside(const string& s, int l,int r, char ch){
    int bal=0; for(int i=l;i<r;++i){ if(s[i]=='(') bal++; else if(s[i]==')') bal--; else if(bal==0 && s[i]==ch) return i; } return -1; }

static Frac parse_factor(int l,int r){
    // trim parentheses
    while(l<r && S[l]=='(' && S[r-1]==')'){
        int bal=0; bool ok=true; for(int i=l;i<r;i++){ if(S[i]=='(') bal++; else if(S[i]==')'){ bal--; if(bal==0 && i!=r-1){ ok=false; break; } } }
        if(ok){ l++; r--; } else break;
    }
    // if contains binary + or - at top-level, treat as sum
    int bal=0; for(int i=r-1;i>=l;--i){ char c=S[i]; if(c==')') bal++; else if(c=='(') bal--; else if(bal==0 && (c=='+'||c=='-')){ 
            if(i==l) continue; char prev=S[i-1]; bool is_binary = (prev==')' || isdigit((unsigned char)prev) || prev=='x');
            if(is_binary) return parse_expr(l,r); 
        } }
    // otherwise it's a term
    Term t = parse_term(l,r);
    return Frac::fromTerm(t);
}

static Frac parse_term_muldiv(int l,int r){
    // split by + and - at top level first (binary only)
    int bal=0; for(int i=r-1;i>=l;--i){ char c=S[i]; if(c==')') bal++; else if(c=='(') bal--; else if(bal==0 && (c=='+'||c=='-')){ 
            if(i==l) continue; char prev=S[i-1]; bool is_binary=(prev==')'||isdigit((unsigned char)prev)||prev=='x'); if(is_binary) return parse_expr(l,r); } }
    // then process * and /
    vector<pair<char, Frac>> parts; // operator before each after first
    int last=l; int depth=0; for(int i=l;i<r;++i){ if(S[i]=='(') depth++; else if(S[i]==')') depth--; else if(depth==0 && (S[i]=='*'||S[i]=='/')){ parts.push_back({'*', parse_factor(last,i)}); parts.push_back({S[i], Frac()}); last=i+1; } }
    parts.push_back({'*', parse_factor(last,r)});
    // fold
    Frac cur = parts[0].second;
    for(size_t i=1;i<parts.size(); i+=2){ char op=parts[i].first; Frac nxt = parts[i+1].second; if(op=='*') cur = mulf(cur, nxt); else cur = divf(cur, nxt); }
    return cur;
}

static Frac parse_expr(int l,int r){
    // find lowest-precedence binary + or - at top-level from right to left to respect left-assoc
    int bal=0; for(int i=r-1;i>=l;--i){ char c=S[i]; if(c==')') bal++; else if(c=='(') bal--; else if(bal==0 && (c=='+'||c=='-')){ 
            if(i==l) continue; char prev=S[i-1]; bool is_binary=(prev==')'||isdigit((unsigned char)prev)||prev=='x'); if(!is_binary) continue; 
            Frac left = parse_expr(l,i); Frac right = parse_term_muldiv(i+1,r); if(c=='+') return add(left,right); else return subf(left,right); } }
    return parse_term_muldiv(l,r);
}

int main(){
    ios::sync_with_stdio(false); cin.tie(nullptr);
    if(!getline(cin, S)) return 0; N=S.size();
    // parse to fraction f, then output f and f'
    Frac f = parse_expr(0,N);
    Frac df = derivate_frac(f);
    print_frac(f, cout); cout<<"\n"; print_frac(df, cout); cout<<"\n";
    return 0;
}

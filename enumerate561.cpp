// Report 561. Search for a *minimal* Church-input beta-enumerator.
// Build with g++ -O3 -std=c++17 enumerate561.cpp -o enumerate561
#define WILD_LIBRARY
#include "wild44.cpp"

namespace choice {
struct Mark { unsigned fv; bool active, erase; int bits; };

// Ignore the closed values that will replace the outer variables.
Mark profile(int s, int depth=0) {
  if (--visits < 0) throw Limit{};
  auto &v=nodes[s];
  if (v.kind >= 0) {
    if (v.kind >= 31) throw Limit{};
    return {v.kind < depth ? 1u<<v.kind : 0u, false, false, 2+v.kind};
  }
  if (v.kind == L) {
    auto a=profile(v.left,depth+1);
    if (!(a.fv & 1)) a.erase=true;
    else if (__builtin_popcount(a.fv) >= 3) a.active=true;
    a.fv >>= 1;
    a.bits += 2;
    return a;
  }
  auto a=profile(v.left,depth), b=profile(v.right,depth);
  return {a.fv|b.fv, a.active||b.active, a.erase||b.erase, 2+a.bits+b.bits};
}

// A nonempty application tree containing just the Church input.
bool numeral(int s, int input) {
  if (--visits < 0) throw Limit{};
  auto v=nodes[s];
  if (v.kind == A) return numeral(v.left,input) && numeral(v.right,input);
  return v.kind == input;
}

// Given any 'extra' closed restricted arguments, the expression is
// convertible to a restricted one. The supplied numeral is positive.
bool restricted(int s, int input, int extra=0) {
  if (--visits < 0) throw Limit{};
  auto v=nodes[s];
  if (v.kind >= 0) return true;
  if (v.kind == L) {
    if (!extra) return !profile(s).active;
    return restricted(v.left,input+1,extra-1);
  }
  int p=v.right,a=v.left;
  if (extra && numeral(a,input)) return restricted(p,input,1);
  if (nodes[a].kind == A && numeral(nodes[a].left,input))
    return restricted(nodes[a].right,input,1) && restricted(p,input);
  return restricted(a,input,extra+1) && restricted(p,input);
}

enum Reason { Open, Lambda, NoErasure, NoCapture, Unroll, Shorter, Power,
              Orbit, Head, End };

int proof(int s, int n) {
  bool function=nodes[s].kind == L;
  int b=function ? nodes[s].left : s;
  if (function && nodes[b].kind == L) return Lambda;
  auto p=profile(b);
  if (!p.erase) return NoErasure;
  if (!p.active) return NoCapture;
  if (p.bits+2*function < n) return Shorter;
  if (restricted(b,function ? 0 : 100)) return Unroll;

  if (function) {
    int args[128],k=0;
    while (nodes[b].kind == A) {
      if (k==128) throw Limit{};
      args[k++]=nodes[b].right;
      b=nodes[b].left;
    }
    if (nodes[b].kind == 0) {
      while (k && numeral(args[k-1],0)) k--;
      if (k<=1) return Power;
      int a=args[k-1];
      if (k==2 && !wild::used(a,0) && !wild::used(args[0],0)) return Orbit;
      // After supplying one seed and k-2 further arguments a binder remains.
      while (k && nodes[a].kind == L) { k--; a=nodes[a].left; }
      if (!k) return Power;
    }
  }
  return Open;
}

int classify(int n, int &s) {
  top=100;
  s=0;
  try {
    for (int it=0; it<12; it++) {
      visits=10000;
      if (int k=proof(s,n)) return k;
      auto &machine=wild::machine;
      machine.reset(900);
      if (machine.act(machine.run(s,0),wild::Many)!=wild::Any) return Head;
      visits=5000;
      changed=false;
      int t=reduce_once(s);
      if (!changed || !fits(t,100)) break;
      s=t;
    }
  } catch (Limit&) {}
  return Open;
}
}

int main(int argc,char **argv) {
  init();
  int last=argc==1 ? 41 : atoi(argv[1]);
  if (argc>2 || last<4 || last>grammar_max) return 2;
  puts("bits,rank,program,reduct");
  fprintf(stderr,"bits,total,open,lambda,no_erasure,no_capture,unroll,shorter,power,orbit,head\n");
  for (int n=4;n<=last;n++) {
    Rank counts[choice::End]={};
    for (Rank r=0;r<grammar[n][0].count;r++) {
      build(0,n,0,r,r!=0);
      int s;
      int k=choice::classify(n,s);
      counts[k]++;
      if (!k) {
        printf("%d,%llu,",n,(unsigned long long)r);
        encode(0);
        putchar(',');
        encode(s);
        putchar('\n');
      }
    }
    fprintf(stderr,"%d,%llu",n,(unsigned long long)grammar[n][0].count);
    for (Rank c:counts) fprintf(stderr,",%llu",(unsigned long long)c);
    fputc('\n',stderr);
  }
  return ferror(stdout)||ferror(stderr)?3:0;
}

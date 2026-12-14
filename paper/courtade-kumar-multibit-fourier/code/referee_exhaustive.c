// Independent referee check (Pass 2) of Theorem 1: exhaustive Gray-code enumeration of all
// subsets A of {-1,1}^n, integer test 4(sum_i S_i^2 - |A|^2) <= |A| 2^n  (S_i = sum_{x in A} x_i),
// counting equality cases. Usage: cc -O3 -o ex referee_exhaustive.c && ./ex 5   (about 18 s for n = 5)

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
// exhaustive check: sum_i S_i^2 <= m^2 + m*2^(n-2), S_i = sum_{x in A} x_i (x_i in +-1)
int main(int argc,char**argv){
  int n=atoi(argv[1]); int N=1<<n;
  long long S[8]={0}; long long m=0;
  uint64_t total=1ULL<<N; uint64_t eq=0, viol=0;
  long long bestnum=-1; // track max of (sum S^2 - m^2)*? relative
  uint64_t g_prev=0;
  // second statistic: max over nonempty of 4*(sumS2 - m^2) / (m*2^n) -> should be <=1
  double maxratio=0; uint64_t argmax=0;
  for(uint64_t k=1;k<total;k++){
    uint64_t g=k^(k>>1); uint64_t diff=g^g_prev; g_prev=g;
    int p=__builtin_ctzll(diff); int add=(g>>p)&1;
    int sgn=add?1:-1; m+=sgn;
    for(int i=0;i<n;i++){ S[i]+= sgn*(((p>>i)&1)?-1:1); }
    long long s2=0; for(int i=0;i<n;i++) s2+=S[i]*S[i];
    long long lhs=4*(s2-m*m); long long rhs=m*(long long)N; // need lhs<=rhs
    if(m>0){
      if(lhs>rhs) viol++;
      else if(lhs==rhs){ eq++; }
      double r=(double)lhs/rhs; if(r>maxratio && lhs!=rhs){maxratio=r;argmax=g;}
    }
  }
  printf("n=%d equality=%llu violations=%llu max non-equality ratio=%.10f (set %llx)\n",n,(unsigned long long)eq,(unsigned long long)viol,maxratio,(unsigned long long)argmax);
  return 0;
}

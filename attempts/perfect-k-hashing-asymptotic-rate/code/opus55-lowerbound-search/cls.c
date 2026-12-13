// Shift-class inner codes: classes c=0..s-1, f_c:[L]->Z_q (f_0=0), words a+f_c(t).
// Draw: class c w.p. lam_c, a uniform. Psep computed exactly (double) by enumerating
// class multisets and a-tuples modulo global shift (a_0 = 0).
// usage: cls q s L iters seed T0     (SA over f with uniform lam)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
int q,s,L,f[16][64]; double lam[16];
static unsigned long long rng=88172645463325252ULL;
static inline unsigned long long xr(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
static inline double ur(){return (xr()>>11)*(1.0/9007199254740992.0);}
double fact(int n){double r=1;for(int i=2;i<=n;i++)r*=i;return r;}
int cls_[10]; double Ptot;
double eval_ms(){ // for current multiset cls_[0..q-1] (sorted), return Pr over a uniform of sep
  int a[10]; a[0]=0; long long cnt=0, tot=0; unsigned full=(1u<<q)-1;
  int n=q-1; long long lim=1; for(int i=0;i<n;i++) lim*=q;
  for(long long x=0;x<lim;x++){ long long y=x; for(int i=1;i<q;i++){a[i]=y%q;y/=q;}
    int ok=0; for(int t=0;t<L&&!ok;t++){unsigned m=0; for(int j=0;j<q;j++){ m|=1u<<((a[j]+f[cls_[j]][t])%q);} if(m==full) ok=1;}
    cnt+=ok; }
  return (double)cnt/lim;
}
double total(){ // sum over multisets
  double P=0; int c[10]; for(int i=0;i<q;i++)c[i]=0;
  while(1){
    for(int i=0;i<q;i++)cls_[i]=c[i];
    // multinomial coefficient * prod lam
    double coef=fact(q), pr=1; int i=0; while(i<q){int j=i; while(j<q&&c[j]==c[i]) j++; coef/=fact(j-i); i=j;}
    for(int k=0;k<q;k++) pr*=lam[c[k]];
    P+=coef*pr*eval_ms();
    int k=q-1; while(k>=0 && c[k]==s-1) k--; if(k<0) break; c[k]++; for(int j=k+1;j<q;j++) c[j]=c[k];
  }
  return P;
}
int main(int argc,char**argv){
  q=atoi(argv[1]);s=atoi(argv[2]);L=atoi(argv[3]); long long iters=atoll(argv[4]); rng^=atoll(argv[5])*2654435761ULL; double T0=atof(argv[6]);
  for(int c=0;c<s;c++){lam[c]=1.0/s; for(int t=0;t<L;t++) f[c][t]= c==0?0:xr()%q;}
  double P=total(), best=P; int bf[16][64]; memcpy(bf,f,sizeof(f));
  for(long long it=0;it<iters;it++){
    double T=T0*(1-(double)it/iters)+1e-12;
    int c=1+xr()%(s-1), t=xr()%L, ns=xr()%q, os=f[c][t]; if(ns==os) continue;
    f[c][t]=ns; double P2=total();
    if(P2>=P || ur()<exp((P2-P)/T)){P=P2; if(P>best){best=P; memcpy(bf,f,sizeof(f));}} else f[c][t]=os;
  }
  memcpy(f,bf,sizeof(f)); P=total();
  printf("q=%d s=%d L=%d Psep=%.12f rate=%.13f\n",q,s,L,P,-log2(1-P)/(L*(q-1)));
  for(int c=0;c<s;c++){for(int t=0;t<L;t++)printf("%d",f[c][t]);printf("\n");}
}

/* Exact maximum code size for binary codes correcting a burst of exactly b deletions (mode 0)
   or of at most b deletions (mode 1), via maximum clique in the complement of the confusion graph
   (MCQ-style branch and bound with greedy-colouring bound). Integer-only; exact.
   usage: ./mis n b mode  */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXV 4096
#define W ((MAXV+63)/64)
static int N, NW;
static uint64_t comp[MAXV][W];
static int best=0, bestset[MAXV], cur[MAXV];
static long long nodes=0;
static int popc(const uint64_t*a){int c=0;for(int i=0;i<NW;i++)c+=__builtin_popcountll(a[i]);return c;}
static void expand(uint64_t *P, int depth){
    nodes++;
    int order[MAXV], col[MAXV], cnt=0;
    uint64_t U[W]; memcpy(U,P,sizeof(uint64_t)*NW);
    int color=0;
    while(1){ /* greedy colouring */
        int any=0; for(int i=0;i<NW;i++) if(U[i]){any=1;break;}
        if(!any)break;
        color++;
        uint64_t Q[W]; memcpy(Q,U,sizeof(uint64_t)*NW);
        for(int i=0;i<NW;i++) while(Q[i]){
            int v=i*64+__builtin_ctzll(Q[i]);
            U[v>>6]&=~(1ULL<<(v&63)); Q[v>>6]&=~(1ULL<<(v&63));
            for(int k=0;k<NW;k++) Q[k]&=~comp[v][k];
            order[cnt]=v; col[cnt]=color; cnt++;
        }
    }
    for(int t=cnt-1;t>=0;t--){
        if(depth+col[t]<=best) return;
        int v=order[t];
        cur[depth]=v;
        uint64_t NP[W]; int any=0;
        for(int k=0;k<NW;k++){NP[k]=P[k]&comp[v][k]; if(NP[k])any=1;}
        if(!any){ if(depth+1>best){best=depth+1; memcpy(bestset,cur,sizeof(int)*(depth+1));} }
        else expand(NP,depth+1);
        P[v>>6]&=~(1ULL<<(v&63));
    }
}
int main(int argc,char**argv){
    int n=atoi(argv[1]), b=atoi(argv[2]), mode=atoi(argv[3]);
    N=1<<n; NW=(N+63)/64;
    /* conflict[x][x'] = 1 if they share an output of some burst length s */
    static unsigned char conf[MAXV][MAXV];
    memset(conf,0,sizeof(conf));
    for(int s=(mode?1:b); s<=b; s++){
        int m=n-s;
        /* map output (as int with length m) -> list of x */
        int M=1<<m;
        int *head=malloc(sizeof(int)*M), *nxt=malloc(sizeof(int)*N*(m+1)), *who=malloc(sizeof(int)*N*(m+1));
        for(int i=0;i<M;i++)head[i]=-1;
        int e=0;
        for(int x=0;x<N;x++){
            int last=-1;
            for(int p=0;p<=m;p++){
                /* delete positions p..p+s-1 counted from MSB (position 0 = MSB) */
                int hi = (p==0)?0: (x>>(n-p));             /* first p bits */
                int lo = x & ((1<<(n-p-s))-1);               /* last n-p-s bits */
                int y = (hi<<(n-p-s)) | lo;
                /* dedupe consecutive identical outputs not needed for correctness */
                if(y==last) continue; last=y;
                who[e]=x; nxt[e]=head[y]; head[y]=e; e++;
            }
        }
        for(int y=0;y<M;y++) for(int a=head[y];a>=0;a=nxt[a]) for(int c=nxt[a];c>=0;c=nxt[c]){
            int u=who[a],v=who[c]; if(u!=v){conf[u][v]=conf[v][u]=1;}
        }
        free(head);free(nxt);free(who);
    }
    for(int u=0;u<N;u++){ memset(comp[u],0,sizeof(uint64_t)*NW);
        for(int v=0;v<N;v++) if(v!=u && !conf[u][v]) comp[u][v>>6]|=1ULL<<(v&63); }
    uint64_t P[W]; memset(P,0,sizeof(P)); for(int v=0;v<N;v++)P[v>>6]|=1ULL<<(v&63);
    int K=0; if(argc>4){K=atoi(argv[4]); best=K;} /* optional K: search only for codes of size > K; if none, max <= K */
    expand(P,0);
    if(K && best==K){printf("n=%d b=%d mode=%s NO code larger than %d exists (upper bound %d) nodes=%lld\n",n,b,mode?"atmost":"exact",K,K,nodes);return 0;}
    printf("n=%d b=%d mode=%s max=%d nodes=%lld code:",n,b,mode?"atmost":"exact",best,nodes);
    for(int i=0;i<best;i++)printf(" %d",bestset[i]); printf("\n");
    return 0;
}

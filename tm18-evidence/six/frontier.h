#ifndef FREAD
#define FREAD(s) ((void)0)
#endif
/* Radius-m overapproximation. Window: (m cells left, head, m cells right).
   Each side also stores m-blocks possibly beginning at distance >=2 from the
   head, in near-to-far order. A translated local window is only admitted if
   its newly exposed half belongs to the old side language. Unseen transition
   and capacity cutoff always mean inconclusive. No time bound is used. */
typedef unsigned long long U64;
#ifndef FMAX
#define FMAX 8
#endif
#ifndef STATES
#define STATES 8
#endif
#define FCAP (STATES<<(2*FMAX+1))
static unsigned visited[FCAP],todo[FCAP],roundNo;
static unsigned side[2][1<<FMAX];
static int Fprime(int n){for(int i=2;i*i<=n;i++)if(n%i==0)return 0;return n>=2;}
static int Fpair(int p,int q){return ((1<<(p+q+3))-1) ^ (1<<(p+1));}
static int Fpush(unsigned x,int* n,unsigned goal){
 if(x==goal)return 0;
 if(visited[x]!=roundNo){visited[x]=roundNo;todo[(*n)++]=x;}
 return 1;
}
/* m <= 8. t[i] = 4*state + 2*right + write, -1 halt, -2 not set.
   Entry state 0, stop state 1, other states symmetric. (0,0) is boot. */
static int Fclosed(int k,int *t,int p,int q,int m,int limit){
 unsigned mask=(1U<<m)-1, bits=2*m+1, start=p?Fpair(p,q):0;
 int to=!p? Fpair(2,2) : p==1? (1<<(q+2))-2 :
          (Fprime(p)&&Fprime(q))?Fpair(p+q,2):Fpair(p-1,q+1);
 unsigned goal=((p==1)<<bits)+((p==1)<<(m+1))+(to & ((2<<m)-1));
 int n=0,si=0,extra;
 if(++roundNo==0){for(int a=0;a<FCAP;a++)visited[a]=0;for(int j=0;j<2;j++)for(int i=0;i<(1<<FMAX);i++)side[j][i]=0;roundNo=1;}
 side[0][0]=side[1][0]=roundNo;
 for(unsigned r=start>>2;r;r>>=1)side[1][r&mask]=roundNo;
 for(int s=0;s<(p?1:k);s++){
    unsigned x=(s<<bits)+(start&((2<<m)-1));
    if(!Fpush(x,&n,goal))return 0;
 }
 do {
    extra=0;
    for(int j=si;j<n;j++){
        unsigned x=todo[j], b=x&1, st=x>>bits, l=(x>>(m+1))&mask, r=(x>>1)&mask;
        FREAD(st*2+b);
        int code=t[st*2+b];
        if(code==-1)continue;
        if(code<0||n>limit)return 0;
        unsigned rt=(code>>1)&1, retreat=rt?l:r, advance=rt?r:l;
        if(side[1-rt][retreat]!=roundNo){side[1-rt][retreat]=roundNo;extra=1;}
        unsigned newRet=((retreat<<1)|(code&1))&mask;
        unsigned base=((code>>2)<<bits)+(advance&1)+(newRet<<(rt?(m+1):1));
        for(unsigned w=advance>>1;w<=mask;w+=1<<(m-1)){
            if(side[rt][w]==roundNo && !Fpush(base+(w<<(rt?1:(m+1))),&n,goal))return 0;
        }
    }
 }while(extra);
 return 1;
}
static const int Ftests[][2]={{1,2},{0,0},{2,2},{2,4},{1,3},{4,2},{3,3},{2,3},{3,2},{2,5},{3,4},{2,7},{2,9},{1,6},{1,4},{1,5},{6,3},{2,6},{2,8},{5,2},{4,4},{2,12},{7,2},{3,6},{4,7},{6,5},{9,2},{4,3}};
static int Fscan(int k,int *t,int from,int to,int num,int limit){
    for(int d=from;d<=to;d++)for(int j=0;j<num;j++)
        if(Fclosed(k,t,Ftests[j][0],Ftests[j][1],d,limit))return 100*d+j;
    return 0;
}

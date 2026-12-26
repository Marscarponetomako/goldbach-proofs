typedef unsigned long long Bits;
#define one(i) (1ULL<<(i))
static int d,D[16][2],maxD,minD,maxCoreTests,sampleLimit;
static int inUse[16][2],counts[12];
static Bits edge[70][2];
typedef struct{unsigned l,r;int s;} CoreTape;
typedef struct{CoreTape x,y;int p,q;} CoreTest;
static CoreTest tests[55];
static int pnt;
int prime(int n){for(int i=2;i*i<=n;i++)if(n%i==0)return 0;return n>=2;}
CoreTape pair(int p,int q){return (CoreTape){0,((1u<<(p+q+3))-1)^(1u<<(p+1)),0};}
void sample(int p,int q){
  CoreTape a=p?pair(p,q):(CoreTape){0,0,-1}, b=(!p)?pair(2,2):p==1?(CoreTape){1,(1u<<(q+2))-2,1}:
  (prime(p)&&prime(q))?pair(p+q,2):pair(p-1,q+1);
  tests[pnt++]=(CoreTest){a,b,p,q};
}
CoreTape orient(CoreTape t,int mirror){
    return !mirror?t:(CoreTape){t.r>>1,(t.l<<1)+(t.r&1),t.s};
}
int classify(unsigned l){
  int n=0;
  if(l)for(int b=31-__builtin_clz(l);b>=0;b--)n=D[n][(l>>b)&1];
  return n;
}
Bits follow(Bits x,int b){
    Bits y=0;
    while(x){int j=__builtin_ctzll(x);x&=x-1;y|=edge[j][b];}
    return y;
}
static inline int noPath(CoreTest task,int mirror){
    CoreTape start=orient(task.x,mirror),end=orient(task.y,mirror);
    int first=k*d,tail=first,cls=classify(end.l);
    /* Nonempty target prefix, followed by an arbitrary number of pad zeroes. */
    unsigned rhs=end.r;
    if(first+32-(rhs?__builtin_clz(rhs):31)>=63)return 0;
    for(int e=0;e<first;e++)edge[e][0]=edge[e][1]=0;
    int at=cls*k+end.s;
    do{
        edge[at][rhs&1]|=one(tail);rhs>>=1;
        at=tail++;edge[at][0]=edge[at][1]=0;
    }while(rhs);
    edge[at][0]=one(at);
    for(int a=0;a<2*k;a++){
        int v=t[a];if(v<0||!(((v>>1)&1)^mirror))continue;
        for(int i=0;i<d;i++)edge[i*k+a/2][a&1]|=one(D[i][v&1]*k+v/4);
    }
    int change;
    do {
        change=0;
        for(int a=0;a<2*k;a++){
            int v=t[a];if(v<0||(((v>>1)&1)^mirror))continue;
            for(int i=0;i<d;i++)for(int u=0;u<2;u++){
                int x=D[i][u]*k+a/2;
                Bits newBits=follow(edge[i*k+v/4][u],v&1);
                if(newBits&~edge[x][a&1]){edge[x][a&1]|=newBits;change=1;}
            }
        }
    }while(change);
    cls=classify(start.l);
    Bits set=start.s<0?((one(k)-1)<<(cls*k)):one(cls*k+start.s);
    rhs=start.r;
    while(rhs&&set){set=follow(set,rhs&1);rhs>>=1;}
    Bits old=0;
    while(old!=set){
        if(set&one(at))return 0;
        old=set;set|=follow(set,0);
    }
    return 1;
}


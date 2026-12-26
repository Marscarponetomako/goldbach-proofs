/* Search for regular nonreachability certificates.
   Choose a DFA for the left half (read far -> near). The right stack,
   including the head, is not truncated. Saturate a backward NFA.
   Test both mirror images. No simulation or timeouts are used to REJECT. */
int scanf(const char*,...);int printf(const char*,...);int fflush(void*);int atoi(const char*);
typedef unsigned long long Bits;
#define one(i) (1ULL<<(i))
static int k,table[48],d,D[16][2],maxD,minD,maxTests,sampleLimit;
static int inUse[16][2],counts[12];
static Bits edge[70][2];
typedef struct{unsigned l,r;int s;} Tape;
typedef struct{Tape x,y;int p,q;} Test;
static Test tests[55];
static int nt;
int prime(int n){for(int i=2;i*i<=n;i++)if(n%i==0)return 0;return n>=2;}
Tape pair(int p,int q){return (Tape){0,((1u<<(p+q+3))-1)^(1u<<(p+1)),0};}
void add(int p,int q){
  Tape a=p?pair(p,q):(Tape){0,0,-1}, b=(!p)?pair(2,2):p==1?(Tape){1,(1u<<(q+2))-2,1}:
  (prime(p)&&prime(q))?pair(p+q,2):pair(p-1,q+1);
  tests[nt++]=(Test){a,b,p,q};
}
Tape orient(Tape t,int mirror){
    return !mirror?t:(Tape){t.r>>1,(t.l<<1)+(t.r&1),t.s};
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
int noPath(Test task,int mirror){
    Tape start=orient(task.x,mirror),end=orient(task.y,mirror);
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
        int v=table[a];if(v<0||!(((v>>1)&1)^mirror))continue;
        for(int i=0;i<d;i++)edge[i*k+a/2][a&1]|=one(D[i][v&1]*k+v/4);
    }
    int change;
    do {
        change=0;
        for(int a=0;a<2*k;a++){
            int v=table[a];if(v<0||(((v>>1)&1)^mirror))continue;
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
int attempt(){
    ++counts[d];
    for(int j=0;j<nt&&j<maxTests;j++)
        for(int rev=0;rev<2;rev++)if(noPath(tests[j],rev)){
            printf("W %d %d %d %d ",tests[j].p,tests[j].q,rev,d);
            for(int i=0;i<d;i++)printf("%d%d",D[i][0],D[i][1]);
            printf("\n");return 1;
        }
    return 0;
}
int gen(int a,int used){
   if(a==2*d)return used==d?attempt():0;
   if(a>=2*used||used+2*d-a<d)return 0;
   for(int t=0;t<d&&t<=used;t++){
        D[a/2][a%2]=t;
        if(gen(a+1,used+(t==used)))return 1;
        if(sampleLimit&&counts[d]>=sampleLimit)return 0;
   }
   return 0;
}
int main(int argc,char**argv){
   k=argc>5?atoi(argv[5]):5;if(k<2||k>19)return 2;minD=argc>1?atoi(argv[1]):1;maxD=argc>2?atoi(argv[2]):4;
   maxTests=argc>3?atoi(argv[3]):5;sampleLimit=argc>4?atoi(argv[4]):0;
   if(maxD>9||minD<1)return 2;
   add(1,2);add(0,0);add(2,2);add(2,4);add(1,3);add(3,2);add(4,2);add(3,3);add(2,3);
   add(3,4);add(4,7);add(2,9);add(9,2);add(3,7);add(5,5);add(4,4);add(4,6);
   char s[120];int line=0;
   while(scanf("%119s",s)==1){
       for(int i=0;i<2*k;i++)table[i]=s[3*i]=='-'?-1:(s[3*i+2]-65)*4+2*(s[3*i+1]=='R')+s[3*i]-48;
       printf("%d %s ",line++,s);
       int win=0;
       for(d=minD;d<=maxD&&!win;d++){counts[d]=0;win=gen(1,1);}
       if(!win)printf("open\n");
       fflush(0);
   }
   return 0;
}

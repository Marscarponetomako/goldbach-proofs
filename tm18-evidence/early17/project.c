/* Shifted arithmetic kernel. Depth-first completion of C1 / J0 / O0
   and unlabelled work rows P,Q,R. All tests are necessary conditions.
   Startup may use any state. See accompanying report for scope. */
#define FMAX 6
#define STATES 18
#include "frontier.h"
int printf(const char*,...); int fflush(void*); int atoi(const char*); long clock(void);
typedef unsigned long long W;
typedef unsigned __int128 Mask;
#define BIT(i) (1ULL<<(i))
#define FLAG(i) (((Mask)1)<<(i))
#define ALL (~(Mask)0)
static int k,w,t[36],split[5],extra=1,nt,cap=130;
static W visits[12],branches[12],closed[15],explored,unknown,per[12],abortAt;
static W incoming[72];
typedef struct {W l,r;int s;} Tape;
typedef struct {W a,b;int p,q,fp;} Test;
static Test jobs[45];
static int labels[45][45];
static int label(int p,int q){
    int parity=(p+q)%2;
    for(int n=p+q;n<=38;n+=2){
        int flag=0;
        for(int a=2;a<=p;a++)if(Fprime(a)&&Fprime(n-a)){flag=1;break;}
        if(!flag)return n;
        p=n;
    }
    return -(2+parity);
}
static void add(int p,int q){
    jobs[nt++]=(Test){p?Fpair(p,q):0,p?((Fprime(p)&&Fprime(q))?
        Fpair(p+q,2):Fpair(p-1,q+1)):Fpair(2,2),p,q,p?label(p,q):label(2,2)};
}
static int pairClass(W r){
    if(r<59||r>>31)return 0;
    int len=64-__builtin_clzll(r);
    W hole=(BIT(len)-1)^r;
    if(!hole||(hole&(hole-1)))return 0;
    int a=__builtin_ctzll(hole)-1,b=len-3-a;
    if(a<1||b<2)return 0;
    return labels[a][b];
}
static int incompatible(int x,int y){return x&&y&&x!=y&&(x>0||y>0);}
/* A pending test stores the exact relative configuration awaiting a
   still unknown move. A budget or stack overflow is only inconclusive. */
typedef struct {W l,r;int wait;int used;} Pending;
static Pending states[12][45];
static int advance(Pending *a,int row,int job,int fuel){
    W l=a->l,r=a->r;
    int s=row,os=s;
    W ol=l,orr=r;
    int h=0,lo=0,hi=0,oh=0;
    for(int i=0;i<fuel;i++){
        int f=2*s+(r&1),v=t[f];
        if(v==-1)return -1;
        if(v==-2){a->l=l;a->r=r;a->wait=f;a->used+=i;return 1;}
        if(v&2){
            if(l>>63)break;
            l=l*2+(v&1);r>>=1;h++;if(h>hi)hi=h;
        }else{
            if(r>>63)break;
            r=(r>>1)*4+2*(v&1)+(l&1);l>>=1;h--;if(h<lo)lo=h;
        }
        s=v/4;
        if(!s&&!l){
            if(r==jobs[job].b){a->wait=-1;return 0;}
            if(incompatible(pairClass(r),jobs[job].fp))return -1;
        }
        if(s==os&&( (l==ol&&r==orr) ||
            (lo==oh&&h>oh&&r==orr) ||
            (hi==oh&&h<oh&&l==ol&&((r^orr)&1)==0)))return -1;
        if(((i+1)&(i+2))==0){ol=l;orr=r;lo=oh=hi=h;os=s;}
    }
    a->wait=-1;return 0;
}
static int blank(int steps){
    for(int z=0;z<k;z++){
        int v=t[2*z];if(v==-2)return 1;
        if(v<0||!(v&1))continue;
        Pending a={0,0,-1,0};
        if(advance(&a,z,0,steps)>=0)return 1;
    }
    return 0;
}
static int prelimit;
/* An underexplored reverse tree yields the full mask, never a rejection.
   With n missing slots, each nontrivial mask must be hit by one of them. */
static Mask pre(Test a,W l,W r,int s,int fuel){
    if(!fuel||!--prelimit)return ALL;
    if((!s||!a.a)&&!l&&r==a.a)return ALL;
    int x=4*s+2+(l&1),y=4*s+((r>>1)&1);
    Mask m=FLAG(x)|FLAG(y);
    W in=incoming[x]|incoming[y];
    while(in){
        int i=__builtin_ctzll(in);in&=in-1;
        if(t[i]&2)m|=pre(a,l>>1,(r<<1)+(i&1),i/2,fuel-1);
        else m|=pre(a,l*2+(r&1),r/4*2+(i&1),i/2,fuel-1);
        if(m==ALL)return ALL;
    }
    return m;
}
static Mask restrictDest(Mask a,int n,int loops){
    Mask req[10];int nr=0;
    for(int j=0;j<loops;j++){
        prelimit=48;
        Mask m=pre(jobs[j],0,jobs[j].b,0,14);
        if(m==ALL)continue;
        if(n==1){a&=m;if(!a)return 0;continue;}
        for(int i=0;i<nr;i++)if(!(req[i]&m)){
            a&=(req[i]|m);if(!a)return 0;
        }
        req[nr++]=m;
    }
    return a;
}
static void emit(){
   if(unknown<1000000){
      printf("open ");
      for(int i=0;i<36;i++){int v=t[i];if(v<0)printf("---");else printf("%d%c%c",v&1,(v&2)?'R':'L','A'+v/4);}
      printf("\n");
   }
   if(++unknown%2000==0)fflush(0);
}
#include "project.h"
static int narrow(){
    D[0][1]=0;
    d=1;
    for(int i=0;i<5;i++)for(int b=0;b<=1;b++)
        if(noPath(tests[i],b))return 1;
    d=2;
    D[0][1]=1;
    for(int a=0;a<=1;a++)for(int b=0;b<=1;b++){
       D[1][0]=a;D[1][1]=b;
       if(noPath(tests[0],0)||noPath(tests[0],1)||noPath(tests[1],1)||noPath(tests[1],0))return 2;
    }
    return 0;
}
static void finish(){
   explored++;
   if(!blank(300)){closed[0]++;return;}
   for(int j=1;j<nt;j++){
       Pending a={0,jobs[j].a,-1,0};
       if(advance(&a,0,j,600)<0){closed[1]++;return;}
   }
   int fail=narrow();if(fail){closed[10+fail]++;return;}
   for(int m=1;m<=FMAX;m++)for(int j=0;j<16;j++)if(Fclosed(18,t,Ftests[j][0],Ftests[j][1],m,24000)){
       closed[1+m]++;return;
   }
   emit();
}
static inline int cbit(Mask a){
    if((W)a)return __builtin_ctzll((W)a);return 64+__builtin_ctzll((W)(a>>64));
}
static W roots[12];
static int aborted=0;
static void go(int dep,int seen,W free,int changed){
   if(aborted)return;
   visits[dep]++;
   if(!free&&abortAt&&visits[dep]>abortAt){aborted=1;return;}
   int slot=-1;
   /* All inherited suspensions have an exact prefix from a mandatory test. */
   for(int j=1;j<nt;j++){
       Pending *z=&states[dep][j];
       if(dep)*z=states[dep-1][j];
       if(z->wait==changed&&advance(z,changed/2,j,cap-z->used)<0){per[dep]++;return;}
       if(z->wait>=0&&slot<0)slot=z->wait;
   }
   if(!free){finish();return;}
   if(!blank(54)){closed[9]++;return;}
   if(dep==0)slot=0;
   else if(dep==1)slot=9;
   if(slot<0)slot=__builtin_ctzll(free);
   if(!(free&BIT(slot))){printf("BAD %d\n",slot);aborted=1;return;}
   if(slot/2>=seen)seen=slot/2+1;
   int n=__builtin_popcountll(free);
   Mask allow=FLAG(4*(seen+(seen<k)))-1;
   if(dep<5&&split[dep]>=0)allow&=FLAG(split[dep]);
   if(n<=2)allow=restrictDest(allow,n,6);
   if(!allow)return;
   branches[dep]++;
   while(allow&&!aborted){
       int v=cbit(allow);allow&=allow-1;
       t[slot]=v;incoming[v]|=BIT(slot);
       go(dep+1,seen+(v/4==seen),free^BIT(slot),slot);
       incoming[v]^=BIT(slot);
   }
   t[slot]=-2;
}
int main(int argc,char**argv){
    k=argc>1?atoi(argv[1]):16;w=argc>2?atoi(argv[2]):1;
    if(k<15||k>18||w<0||w>1)return 2;
    for(int a=0;a<5;a++)split[a]=argc>3+a?atoi(argv[3+a]):-1;
    if(argc>8)abortAt=atoi(argv[8]);
    const char* raw="???0RK---1RF1RC1RL0LN0RD0RO???0RA0RD0RG1LN0LH1LI0LI0LJ0RC1RM???1RB1RE1RF0RM1RG1LH1RD0RO0RD??????????????????";
    W free=0;
    for(int i=0;i<36;i++){
        char c=raw[3*i];
        int v= c=='-'||i>=2*k?-1:c=='?'?-2:(raw[3*i+2]-65)*4+2*(raw[3*i+1]=='R')+c-48;
        if(i==10)v+=w;
        if(v==-2)free|=BIT(i);
        if(v>=0)incoming[v]|=BIT(i);
        t[i]=v;
    }
    for(int x=1;x<30;x++)for(int y=2;y<30;y++)labels[x][y]=label(x,y);
    add(0,0);add(2,2);add(4,2);add(2,4);add(2,3);add(3,3);
    add(3,4);add(3,2);add(2,6);add(4,3);add(4,7);add(2,9);add(5,3);
    for(int j=1;j<nt;j++){
        states[0][j]=(Pending){0,jobs[j].a,-1,0};
        if(advance(&states[0][j],0,j,250)<0)return 2;
        states[0][j].used=0;
    }
    sample(0,0);sample(3,3);sample(2,2);sample(4,2);sample(2,4);
    long start=clock();
    go(0,15,free,-3);
    for(int q=0;q<3;q++){
        printf(q==0?"visits":q==1?"early":"branches");
        for(int i=0;i<10;i++)printf(" %llu",q==0?visits[i]:q==1?per[i]:branches[i]);
        printf("\n");
    }
    printf("closed");for(int i=0;i<13;i++)printf(" %llu",closed[i]);printf("\n");
    printf("Case 0 holes %d total %llu left %llu sec %.3f interrupted %d\n",__builtin_popcountll(free),explored,unknown,.001*(clock()-start),aborted);
    return aborted?4:0;
}
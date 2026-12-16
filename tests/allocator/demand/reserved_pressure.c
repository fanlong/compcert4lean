#pragma reserve_register "rbx"
#pragma reserve_register "rbp"
#pragma reserve_register "r12"
#pragma reserve_register "r13"
#pragma reserve_register "r14"
#pragma reserve_register "r15"
int f(volatile int*p,int*q,long k,int d){int v0=p[0];int v1=p[1];int v2=p[2];int v3=p[3];int v4=p[4];int v5=p[5];int v6=p[6];int v7=p[7];int v8=p[8];int v9=p[9];int v10=p[10];int v11=p[11];int v12=p[12];int v13=p[13];int v14=p[14];int v15=p[15];int v16=p[16];int v17=p[17];int v18=p[18];int v19=p[19];int v20=p[20];int v21=p[21];int v22=p[22];int v23=p[23]; int x=(v1/v2)%v3; q[k+v4]=x/d; return v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+x;}

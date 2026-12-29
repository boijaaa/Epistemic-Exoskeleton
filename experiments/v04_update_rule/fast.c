/* Optional scoring accelerator. Integer arithmetic, no optimizer or labels
   leave this simulator; the evaluated program receives only p and miss. */
#include <stdint.h>
int loss(const int8_t *lut,const int8_t *features,const int8_t *examples,
         const int8_t *targets,int nt,int length,int d,int radius) {
    int w[128], wrong = 0, width=2*radius+1;
    for(int t=0;t<nt;t++){
        for(int j=0;j<d;j++) w[j]=0;
        for(int k=0;k<length;k++){
            int x=examples[t*length+k];
            const int8_t *z=features+x*d;
            int score=0;
            for(int j=0;j<d;j++) score+=w[j]*z[j];
            int p=(score>0), e=(p!=targets[t*8+x]);
            wrong+=e;
            const int8_t *state=lut+((p*2+e)*2)*width+radius;
            for(int j=0;j<d;j++) w[j]=state[z[j]*width+w[j]];
        }
    }
    return wrong;
}

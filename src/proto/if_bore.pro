/* if_bore.c */
char_u* bore_statusline(int flags);
void ex_borefind(exarg_T *eap);
void ex_boresln(exarg_T *eap);
void ex_boreopen(exarg_T *eap);
void ex_boretoggle(exarg_T *eap);
void ex_borebuild(exarg_T *eap);
void ex_boreproj(exarg_T *eap);
void ex_boreconfig(exarg_T *eap);
void ex_Boreopenselection(exarg_T *eap);
void f_bore_filter(typval_T *argvars, typval_T *rettv);
void f_bore_findpoll(typval_T *argvars, typval_T *rettv);
/* vim: set ft=c : */

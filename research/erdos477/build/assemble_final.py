# Builds the single final proof file: python3 -I assemble_final.py <out>
import sys
R='/Users/nicolash/Dev/MathSolver/research/erdos477/'
def body(path):
    t=open(path,encoding='utf-8').read()
    i=t.index("namespace OMA477")+len("namespace OMA477")
    j=t.rindex("end OMA477")
    return t[i:j]
main=body(R+'lean/e477_main.lean').replace("\nopen Finset\nopen ArithmeticFunction (vonMangoldt)\n","\n",1)
mv=body(R+'lean/e477_mv.lean').replace("\nopen Polynomial NumberField\n","\n",1)
out="import FormalConjectures.ErdosProblems.«477»\nimport Mathlib\n\nnamespace OMA477\n\nsection sieve\n\nopen Finset\nopen ArithmeticFunction (vonMangoldt)\n"+main+"\nend sieve\n\nsection meanvalue\n\nopen Polynomial NumberField\n"+mv+"\nend meanvalue\n"
parts=['small_a','small_b','final_b','chain_b','split','core_roots','core_series','core_chars','core_weights',
       'core_assembly','red_classes','red_arcs','red_bad','red_main','fin_blocks','fin_large','fin_goodT','fin_final']
for name in parts:
    out+="\n"+open(R+'build/'+name+'.lean',encoding='utf-8').read()+"\n"
out+="\nend OMA477\n\ntheorem OMA.disproof : ¬ (type_of% @Erdos477.erdos_477.variants.X_pow_three) :=\n  OMA477.disproof_final\n"
lines=[l for l in out.split("\n") if not l.startswith("#print") and not l.startswith("set_option")]
out="\n".join(lines)
open(sys.argv[1],'w',encoding='utf-8').write(out)
print(out.count("\n"),"lines",len(out.encode("utf-8")),"bytes")

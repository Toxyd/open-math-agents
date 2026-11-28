# Builds one Lean file from the parts: python3 -I assemble.py <out> [extra part files...]
import sys
R='/Users/nicolash/Dev/MathSolver/research/erdos477/lean/'
def body(path):
    t=open(path,encoding='utf-8').read()
    i=t.index("namespace OMA477")+len("namespace OMA477")
    j=t.rindex("end OMA477")
    return t[i:j]
main=body(R+'e477_main.lean').replace("\nopen Finset\nopen ArithmeticFunction (vonMangoldt)\n","\n",1)
mv=body(R+'e477_mv.lean').replace("\nopen Polynomial NumberField\n","\n",1)
out="import Mathlib\n\nnamespace OMA477\n\nsection sieve\n\nopen Finset\nopen ArithmeticFunction (vonMangoldt)\n"+main+"\nend sieve\n\nsection meanvalue\n\nopen Polynomial NumberField\n"+mv+"\nend meanvalue\n"
for extra in sys.argv[2:]:
    out+="\n"+open(extra,encoding='utf-8').read()+"\n"
out+="\nend OMA477\n"
open(sys.argv[1],'w',encoding='utf-8').write(out)
print(out.count("\n"),"lines")

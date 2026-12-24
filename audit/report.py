"""Generate the result index and dependency figures from audit logs. Run at the Lake root."""
from pathlib import Path
from html import escape
import csv, json, re
from xml.etree import ElementTree as ET

out = Path("audit")
prefix = "PolynomialWigner.Paper45."
source = Path("PolynomialWigner_Paper")
rows = list(csv.DictReader(open("blueprint/obligations.csv", encoding="utf-8-sig")))
assert len(rows) == 39 and {x['id'] for x in rows} == {x['id'] for x in json.load(open('blueprint/statements.json'))}
assert set(source.glob("*.lean")) == {source/(s.split(".")[-1]+".lean") for s in Path("PolynomialWigner_Paper.lean").read_text().splitlines()}
roots = re.findall(r'#check PolynomialWigner.Paper45.([\w.]+)', (out/"Types.lean").read_text())
types = (out/"Types.txt").read_text()
assert 'error:' not in types
log = (out/"Verify.log").read_text()
assert 'error:' not in log and 'sorryAx' not in log
reach, size, axes = {}, {}, {}
def items(s): return {x.strip() for x in s.strip('[] \n').split(',') if x.strip()}
for chunk in log.replace(prefix,'').split("AUDIT|")[1:]:
    n, ax, count, sub = chunk.split('|')
    reach[n], size[n], axes[n] = items(sub), int(count), items(ax)
    assert axes[n] <= {'propext','Classical.choice','Quot.sound'}
assert list(reach) == roots and len(roots)==85
replay = (out/"Replay.log").read_text().strip()
assert 'PASS replayed' in replay and 'PASS found all' in replay and 'Omitting axiom' not in replay
src = {}
for f in source.glob('*.lean'):
    for i,line in enumerate(f.read_text().splitlines(),1):
        m=re.match(r'theorem ([^\s(]+)',line)
        if m: src.setdefault(m[1],[]).append((f,i))
def location(n):
    opts=src.get(n,[]) or src.get(n.split('.')[-1],[])
    if len(opts)!=1:
        opts=[(f,i) for f,i in opts if ('namespace '+prefix+n.rsplit('.',1)[0]) in f.read_text()]
    assert len(opts)==1,(n,opts)
    return opts[0]
def link(n):
    f,i=location(n)
    return f'[`{n}`](../{f}#L{i})'
def typeLine(n):
    return next(i for i,l in enumerate(types.splitlines(),1) if l.split(' ')[0].split('.{')[0]==prefix+n)
for n in roots:
    typeLine(n)
    assert n not in reach[n] and all(reach[d] <= reach[n] for d in reach[n])
def covers(n,subset):
    ds = reach[n] & set(subset)
    return sorted(ds-set().union(*(reach[d] for d in ds)))
sides = {
 '3.6':['physicalBoundary'], '3.7':['assembleTwoPoint'], '3.10':['genericDetIdentity'],
 '4.2':['twoEvent'], '4.3':['meanStrip'], '4.6':['directions','covariancePair'],
 '4.7':['momentCore'], '4.8':['regularGramLaw'], '5.1':['windowError_eq_sum'],
 '5.2':['windowMean'], '6.1':['gapMean','physicalLoops'], '6.2':['characterizationWithIntensity','sineIntensity'],
 '6.4':['projectedSymmetry'], '6.8':['realCompression'], '6.9':['basisWindow'],
 'A.1':['replacementDisk','radius_small'], 'A.4':['Cycle.parity'], 'A.5':['higherBound'],
 '1.4':['bulkWithIntensity']}
names={}
for row in rows:
    key=row['id']
    names[key]=['freeBertini','genericAtoms','allSizeNilpotence'] if key=='3.11' else [row['planned_declaration'].split('.')[-1]]
alln=sum(names.values(),[])
assert len(set(alln))==41 and alln==roots[:41]
main=reach['bulk']|{'bulk'}
number={n:key for key,ns in names.items() for n in ns}
number.update(dict(zip(names['3.11'],['3.11a','3.11b','3.11c'])))
lines=['# Formalization audit','',
'The 39 numbered results have 41 primary declarations because Theorem 3.11 has three parts. The main convergence proof reaches **%d of 41** including itself. Each row below links to its Lean source. The other ten declarations have separate proofs. The final column identifies related results, including the stronger forms used internally.' % len(main.intersection(alln)), '',
'[Dependency diagram](Dependencies.svg) · [All results in Mermaid](Graph.md) · [Proof log](Verify.log) · [Elaborated types](Types.txt) · [Statement register](../blueprint/statements.json) · [Updated CSV](Results.csv)', '',
'## What Lean checked','',
f'All {len(roots)} audited declarations passed the axiom and dependency checks. Across them Lean reports only `propext`, `Classical.choice` and `Quot.sound`. The audit rejects the six older shortcuts named in [Verify.lean](Verify.lean), including both old endpoints, two approximate hierarchy proofs and the mesoscopic maximum theorem. It also requires specific positive dependencies in the new proof. The audit walks proof values through the three project module families. The axiom test uses Lean’s full transitive collection.',
'',
f'The proof of {link("bulk")} reaches {size["bulk"]:,} project declarations including itself. With {link("bulkWithIntensity")} the count is {size["bulkWithIntensity"]:,}. Imported mathlib declarations are outside these counts. A reference to a theorem can pass through definitions or other helper proofs. An import alone creates no edge.',
'','The [kernel replay](replay.py) covered both local libraries and their Bourgade–Huang imports.','', '~~~text',replay,'~~~','',
'The replay uses the installed Lean kernel with mathlib and other base libraries already imported. It rejects safe project axioms, skips unsafe and partial constants, and checks the transitive axiom set across all replayed theorems. The tests verify Lean statements and recorded dependencies. Correspondence with the manuscript also requires checking the mathematical definitions and the section hypotheses.',
'','## Theorem index','',
'“Used” includes the main declaration itself. “Separate” means the primary name is outside its proof closure. The final column includes supplementary proofs, some used in the closure and some independently checked. See the [proof guide](../README.md) for the changes from the earlier repository.',
'','| Result | PDF page | Primary Lean declaration | In `bulk` | Related declarations |','|---|---:|---|---|---|']
with open(out/'Results.csv','w',newline='',encoding='utf-8-sig') as file:
    w=csv.writer(file)
    w.writerow(['number','kind','title','pdf_page','prior_assessment','blueprint_action','verified_declarations','source','in_bulk','extra_declarations','Lean_check','blueprint_change'])
    for row in rows:
        key=row['id']
        ns=names[key]
        uses='Used' if set(ns)<=main else 'Separate'
        extra=sides.get(key,[])
        title=row['title'].replace('D_N','Dₙ')
        lines.append(f'| {key} · {title} | {row["pdf_page"]} | '+', '.join(map(link,ns))+' | '+uses+' | '+', '.join(map(link,extra))+' |')
        w.writerow([key,row['kind'],row['title'],row['pdf_page'],row['prior_assessment'],row['action'],' '.join(prefix+n for n in ns),' '.join('%s:%s'%location(n) for n in ns),uses,' '.join(extra),'PASS',row['change']])
lines+=['','## How the separate proofs relate to the main argument','',
'* **2.7** proves level invariance independently. The kernel argument can use the original minimality witness at its given level.',
'* **3.6** packages boundary properties in one theorem. The main argument uses boundary and density lemmas individually. The physical specialization obtains the strip and the Stieltjes identity from (R) and the realization.',
'* **3.7** and the local laws use `assembleTwoPoint` with `uniformControl`. This works for the given auxiliary index type.',
'* **4.6** proves the ordered identities and both trace bounds separately. The main path reuses the existing coordinate contraction machinery and applies `covariancePair` for the diagonal and transpose error.',
'* **A.4** and the odd-cycle gain share `Cycle.parity`. **A.5** specializes `higherBound` to the moment and dual tests. The main argument takes the mixed-power estimate directly.',
'* **4.7** rotates the trace estimate from `momentCore`. **4.2** projects the uniform law from `twoEvent`. **4.3** projects the mean estimate from `meanStrip`. The proof of 5.2 uses that strip with its extra stability data.',
'* **5.1** includes `windowError_eq_sum`, which is the identity needed for 5.2. The full statement also handles arbitrary regularized observables.',
'','## Reading assumptions and scope','',
'* For 3.11(b), the incidence proof and determinant reduction replace parts of the cited algebraic argument. The invariant subspace and its dual suffice for 3.12. See [GenericAtoms.md](../blueprint/GenericAtoms.md).',
'* For A.1, use both the replacement estimate and the integrated remainder. The derivative calculus treats real and imaginary directions as two real coordinates at the same entry. For 4.8, `regularGramLaw` applies `regularHS` using the joint event from 4.2.',
'* For 6.2, a particle-generated function is represented by its anchored counting state. The stronger pointwise criterion requires all moments at i. The compact-uniform version with the intensity conclusion is `characterizationWithIntensity`. The limit is the pinned Gaussian β counting law. The intensity proof uses stationarity and the mean of the Poisson kernel.',
'* The two physical input classes are β = 1 and 2. The β = 1 hypothesis is reality of the polynomial. Compression justifies the transpose calculation with a possibly complex pencil. No extra reality hypothesis on its coefficients is required.',
'','## Complete dependency table','',
'For each proof the final column gives its nearest prerequisites among the audited names. This is the transitive reduction of the recorded reachability relation. A dash means the proof uses no other selected name. Follow the type links for the actual Lean hypotheses.',
'','| Declaration | Project closure | Nearest audited prerequisites |','|---|---:|---|']
for n in roots:
    ds=covers(n,roots)
    lines.append(f'| [`{n}`](Types.txt#L{typeLine(n)}) | {size[n]:,} | '+(', '.join('`'+x+'`' for x in ds) or '—')+' |')
(out/'Results.md').write_text('\n'.join(lines)+'\n')

# Every displayed arrow is checked against the proof-value traversal.
svg=['''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1410 1960" width="1410" height="1960">
<title>Polynomial Wigner universality · Lean proof dependencies</title>
<defs><marker id="arr" markerWidth="8" markerHeight="8" refX="6" refY="3" orient="auto"><path d="M0 0L6 3L0 6Z" fill="#46667b"/></marker></defs>
<rect width="1410" height="1960" fill="#f3f6f8"/>
<g font-family="Helvetica Neue,Arial,sans-serif" fill="#153246">''']
def text(x,y,s,size=19,color='#153246',weight='400',anchor='start'):
    svg.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" fill="{color}" font-weight="{weight}">{escape(s)}</text>')
text(46,48,'POLYNOMIAL WIGNER    /    45-PAGE MANUSCRIPT',17,'#00766c','700')
text(46,99,'How the Lean proof reaches bulk universality',43,weight='700')
text(46,136,'An arrow follows an actual proof dependency, possibly through intermediate lemmas. Repeated boxes connect the panels.',20)
text(46,169,'Blue boxes give selected results. Green boxes give shared proofs or conclusions. Small labels are Lean names.',19,'#46667b')
def panel(y,h,label,nodes,edges):
    svg.append(f'<rect x="30" y="{y}" width="1350" height="{h}" rx="15" fill="white" stroke="#dce5ea"/>')
    text(54,y+36,label,23,weight='700')
    pos={}
    for item in nodes.strip().splitlines():
        c,r,n,t=item.split(' ',3)
        pos[n]=(165+270*float(c),y+91+96*float(r),t)
    for pair in edges.split():
        a,b=pair.split('>')
        assert a in reach[b],(a,b)
        x,y1,_=pos[a]
        u,v,_=pos[b]
        if a=='regularHS' and b=='meanStrip':
            path=f'M{x} {y1+30} V{y1+48} H1110 V{v-51} H{u+77} V{v-32}'
        elif y1==v:
            d=1 if x<u else -1
            path=f'M{x+d*118} {y1} H{u-d*120}'
        else:
            assert y1<v
            mid=(y1+v)/2
            if v-y1>98:
                mid=v-48
                path=f'M{x} {y1+30} V{mid-6} Q{x} {mid} {x-6 if x>u else x+6} {mid} H{u+6 if x>u else u-6} Q{u} {mid} {u} {mid+6} V{v-32}'
            else:
                path=f'M{x} {y1+30} C{x} {mid+6} {u} {mid-6} {u} {v-32}'
        svg.append(f'<path d="{path}" fill="none" stroke="#46667b" stroke-width="2" marker-end="url(#arr)"><title>{a} → {b}</title></path>')
    for n,(x,v,t) in pos.items():
        strong=n in ['bulkWithIntensity','bulk','loopRate','genericRS','weakQUE']
        helper=n not in number
        fill,fg,sub=('#076c62','white','#cff5ee') if strong else (('#e0f4eb','#075949','#146d60') if helper else ('#e9f1fa','#163b5a','#305d7d'))
        svg.append(f'<g><title>{prefix+n}</title><rect x="{x-118}" y="{v-30}" width="236" height="60" rx="8" fill="{fill}"/>')
        text(x,v-4,t,min(18,425/len(t)),fg,'700','middle')
        text(x,v+18,n,min(15,385/len(n)),sub,'400','middle')
        svg.append('</g>')
panel(193,335,'01   /   Generic regularity at bulk energies','''
0 0 noCommonKernel 2.8   Common kernel
1 0 detIdentity 3.10   Determinant
2 0 allSizeNilpotence 3.11c   Nilpotence
3 0 physicalMDE 3.1   Dyson equation
4 0 genericR 3.8   Generic (R)
0 1 freeBertini 3.11a   Free Bertini
1 1 normalizedIrreducible 3.12   Irreducibility
2 1 genericAtoms 3.11b   Generic atom
3 1 irreducibleS 3.9   Condition (S)
2 2 genericRS 3.3   Generic (R) and (S)
''','''noCommonKernel>normalizedIrreducible detIdentity>normalizedIrreducible
allSizeNilpotence>genericAtoms genericAtoms>normalizedIrreducible physicalMDE>irreducibleS
freeBertini>genericRS normalizedIrreducible>genericRS irreducibleS>genericRS genericR>genericRS''')
panel(543,432,'02   /   Local laws, fluctuation moments and the expected window sum','''
0 0 chainBounds A.2   Chain estimates
1 0 Cycle.parity A.4   Cycle parity
2 0 oneLaw 4.1   One resolvent
3 0 schurIdentities 2.10   Schur and Ward
0 2 covariancePair 4.6   Covariance error
0 1 derivativeCuts A.3   Derivatives
1 1 higherBound A.5   Cumulant bound
2 1 priorBounds 4.5   Prior bounds
3 1 replacementDisk A.1   Entry variation
4 0 regularHS 4.8   Regular chain
0 3 assembleTwoPoint 3.7   Stability
1 2 momentCore 4.7   Even moments
2 2 entryRemainder A.1   Remainder
3 2 defectIdentities 4.4   Exact defects
4 2 windowError_eq_sum 5.1   Window identity
1 3 twoEvent 4.2   Joint event
2 3 meanStrip 4.3   Mean on strip
3 3 weakQUE 5.2   Weak QUE
''','''chainBounds>derivativeCuts derivativeCuts>higherBound Cycle.parity>higherBound oneLaw>priorBounds
schurIdentities>priorBounds schurIdentities>replacementDisk schurIdentities>regularHS
higherBound>momentCore priorBounds>entryRemainder replacementDisk>entryRemainder entryRemainder>momentCore
assembleTwoPoint>twoEvent momentCore>twoEvent twoEvent>meanStrip defectIdentities>meanStrip
meanStrip>weakQUE windowError_eq_sum>weakQUE covariancePair>momentCore regularHS>meanStrip''')
panel(990,335,'03   /   From microscopic estimates to the loop equations','''
0 0 microBounds 6.5   Microscopic event
1 0 globalOverlaps 5.4   Global overlaps
2 0 realCompression Real compression
3 0 spectralCorrections 6.8   Spectral terms
4 0 weakQUE 5.2   Weak QUE
0 1 schwingerDyson 6.4   Schwinger–Dyson
1 1 profile 6.6   Profile
2 1 quadraticReduction 6.7   Reduction
3 1 corrections 6.9   Corrections
4 1 gapMean Expected error
2 2 loopRate 6.1   Loop rate
''','''microBounds>schwingerDyson microBounds>profile globalOverlaps>profile
realCompression>spectralCorrections spectralCorrections>corrections profile>quadraticReduction
quadraticReduction>corrections corrections>gapMean weakQUE>gapMean schwingerDyson>loopRate gapMean>loopRate''')
panel(1340,335,'04   /   The limiting counting law and its scale','''
0 0 minimalExists 2.9   Minimal pencil
1 0 genericRS 3.3   Generic regularity
2 0 loopRate 6.1   Loop rate
3 0 characterization 6.2   Characterization
4 0 Intensity.stationary Stationarity
1 1 bulk 1.4   Convergence
2 1 regularEnergy 6.3   Regular energy
4 1 sineIntensity Intensity 1/π
2.5 2 bulkWithIntensity 1.4   With normalization
''','''minimalExists>bulk genericRS>bulk loopRate>regularEnergy characterization>regularEnergy
regularEnergy>bulk characterization>Intensity.stationary Intensity.stationary>sineIntensity
sineIntensity>bulkWithIntensity bulk>bulkWithIntensity''')
text(49,1722,'How to read the proof paths',24,weight='700')
for j,s in enumerate([
    'The diagram selects dependencies. The complete table in Results.md includes each audited declaration and its prerequisites.',
    'Panel 02 uses the mixed-power moment estimate before specializing to the marked trace. The same strip controls all regular tests.',
    'For 4.6 the covariance error bound is used in the proof. The ordered identities are proved separately in covarianceIdentities.',
    'Lemma 2.7 proves invariance under a level shift. The main argument uses the given minimality witness directly.',
    'Lemma 3.6 packages the physical boundary estimates. Their individual ingredients enter regularity and stability.',
    'The numbered labels by shared proofs identify the corresponding paper results. See the index for their full statements.'
]):
    text(49,1761+j*31,s,18,'#345264')
svg.append('</g></svg>')
ET.fromstring(''.join(svg))
(out/'Dependencies.svg').write_text('\n'.join(svg)+'\n')
print(f'Validated {len(rows)} results and {len(roots)} audited declarations.')

# A more detailed, renderer-independent graph source for the whole register.
graph = ['# Result dependencies in Lean','',
    'This diagram includes every numbered result, the 3.11 subclaims and selected shared lemmas. An arrow runs from prerequisite to dependent result. A path through other selected declarations suppresses a redundant arrow. The grey declarations are proved separately from the combined endpoint. Green denotes the two main conclusions.',
    '', '~~~mermaid', 'flowchart TD']
shown = list(dict.fromkeys(alln + sum(sides.values(),[]) + ['Intensity.stationary','Intensity.factorValue','sineMeanMeasure']))
ids = {n:'n'+str(i) for i,n in enumerate(shown)}
for n in shown:
    title=(number[n]+' · ' if n in number else '')+n
    graph.append(f'  {ids[n]}["{title}"]')
for n in shown:
    for d in covers(n,shown):
        graph.append(f'  {ids[d]} --> {ids[n]}')
graph+=['  classDef side fill:#e6eaec,color:#314355,stroke:#8e989e',
        '  classDef main fill:#00685a,color:white,stroke:#00685a',
        '  class '+','.join(ids[n] for n in shown if n not in reach['bulkWithIntensity'] and n!='bulkWithIntensity')+' side',
        '  class '+ids['bulk']+','+ids['bulkWithIntensity']+' main','~~~','']
(out/'Graph.md').write_text('\n'.join(graph))

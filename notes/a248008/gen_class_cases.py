import sys
P=sys.argv[1].split(',')          # e.g. a,b,c,d,e
name=sys.argv[2]; out=sys.argv[3]
top=P[-1]
L=[]
def w(s=""): L.append(s)
def prod(xs): return " * ".join(xs) if xs else "1"
def sprod(xs): return " * ".join(f"({y} + 1)" for y in xs) if xs else "1"
def ne(x,y): return f"(prime_ne_dvd h{x} h{y} (by omega))"
def notdvd_prod(y,xs):   # ¬ y ∣ x1*x2*...
    t=ne(y,xs[0])
    for z in xs[1:]: t=f"(not_dvd_mul_of h{y} {t} {ne(y,z)})"
    return t
def cop_prime_prod(x,ys):  # Coprime x (y1*y2*..)
    t=f"((Nat.coprime_primes h{x} h{ys[0]}).2 (by omega))"
    for z in ys[1:]: t=f"(Nat.Coprime.mul_right {t} ((Nat.coprime_primes h{x} h{z}).2 (by omega)))"
    return t
def cop_prod_prod(xs,ys):
    t=cop_prime_prod(xs[0],ys)
    for x in xs[1:]: t=f"(Nat.Coprime.mul_left {t} {cop_prime_prod(x,ys)})"
    return t
def pos_prod(xs):
    t=f"h{xs[0]}.pos"
    for z in xs[1:]: t=f"(Nat.mul_pos {t} h{z}.pos)"
    return t
def cls(xs):
    t=f"(class_one h{xs[0]} h{xs[0]}3)"
    for z in xs[1:]: t=f"(class_mul {t} h{z} h{z}3)"
    return t
def nd(y,z): return f"nd_{y}{z}"     # ¬ y ∣ z + 1
def notdvd_sprod(y,zs):
    t=nd(y,zs[0])
    for z in zs[1:]: t=f"(not_dvd_mul_of h{y} {t} {nd(y,z)})"
    return t
def sigma_proof(V, ind):
    # have hsV : sigma 1 (prod V) = sprod V
    w(f"{ind}have hsV : sigma 1 ({prod(V)}) = {sprod(V)} := by")
    rws=[]
    for i in range(len(V)-1,0,-1):
        rws.append(f"sigma_mul_prime h{V[i]} {notdvd_prod(V[i],V[:i])}")
    rws.append(f"sigma_prime' h{V[0]}")
    w(f"{ind}  rw [{', '.join(rws)}]")
def leaf(K,V,ind):
    K=sorted(K,key=P.index); V=sorted(V,key=P.index)
    w(f"{ind}-- K = {{{', '.join(K)}}}, V = {{{', '.join(V)}}}")
    sigma_proof(V,ind)
    if not K:
        n=prod(P)
        w(f"{ind}have hres := saturated_merge (K := 1) (V := {n}) one_pos {pos_prod(P)}")
        w(f"{ind}  (by have := {pos_prod(P[:-1])}; have := h{top}.two_le; nlinarith)")
        w(f"{ind}  (Nat.coprime_one_left _)")
        w(f"{ind}  (fun x hx h => absurd (Nat.dvd_one.1 h) hx.one_lt.ne')")
        w(f"{ind}  (by")
        w(f"{ind}    have h1 : sigma 1 (1 ^ 2) = 1 := by simp")
        w(f"{ind}    rw [h1, one_mul, hsV]")
        t=f"(cop_of_not_dvd h{V[0]} {notdvd_sprod(V[0],V)})"
        for y in V[1:]: t=f"(Nat.Coprime.mul_left {t} (cop_of_not_dvd h{y} {notdvd_sprod(y,V)}))"
        w(f"{ind}    exact {t})")
        w(f"{ind}obtain ⟨m, hm0, hm⟩ := hres")
        w(f"{ind}refine ⟨m, hm0, ?_⟩")
        w(f"{ind}rw [one_mul] at hm; exact hm")
        return
    E=None; X=K; EL=[]
    if len(K)>=4:
        EL=K[:len(K)-3]; E="("+prod(EL)+")"; X=K[len(K)-3:]
    if len(EL)>2: raise SystemExit("too many merged")
    if len(X)==1: H="{1, 2}"; Lv=2; bound=5
    elif len(X)==2: H="{1, 2, 3}"; Lv=6; bound=5
    else:
        if len(V)>=2: H="{1, 2, 3, 4}"; Lv=12; bound=5
        else: H="{1, 2, 3, 6}"; Lv=6; bound=11
    Xs="{"+", ".join(X)+"}"
    # u
    rest=sprod(V[1:]) if len(V)>1 else None
    if Lv==2: u=f"3 * w{V[0]}"+(f" * ({rest})" if rest else ""); rw=[f"hw{V[0]}"]
    elif Lv==6: u=f"w{V[0]}"+(f" * ({rest})" if rest else ""); rw=[f"hw{V[0]}"]
    else:
        rest2=sprod(V[2:]) if len(V)>2 else None
        u=f"3 * w{V[0]} * w{V[1]}"+(f" * ({rest2})" if rest2 else ""); rw=[f"hw{V[0]}",f"hw{V[1]}"]
    w(f"{ind}have hPi : {sprod(V)} = {Lv} * ({u}) := by rw [{', '.join(rw)}]; try ring")
    # x | u for x in X
    for x in X:
        bigger=[y for y in V if P.index(y)>P.index(x)]
        smaller=[y for y in V if P.index(y)<P.index(x)]
        cof=sprod(smaller)
        w(f"{ind}have hu_{x} : {x} ∣ {u} := by")
        w(f"{ind}  have h1 : {x} ∣ {sprod(V)} := hK_{x}.trans ⟨{cof}, by ring⟩")
        w(f"{ind}  rw [hPi] at h1")
        cl={2:f"k2{x}",6:f"c6{x}",12:f"(by rw [show (12 : ℕ) = 2 * 6 by norm_num]; exact Nat.Coprime.mul_right k2{x} c6{x})"}[Lv]
        w(f"{ind}  exact (Nat.Coprime.dvd_of_dvd_mul_left {cl} h1)")
    # hprod
    if len(X)==1:
        w(f"{ind}have hprod : ∏ x ∈ ({Xs} : Finset ℕ), x = {X[0]} := Finset.prod_singleton _ _")
    elif len(X)==2:
        w(f"{ind}have hprod : ∏ x ∈ ({Xs} : Finset ℕ), x = {X[0]} * {X[1]} := Finset.prod_pair (by omega)")
    else:
        w(f"{ind}have hprod : ∏ x ∈ ({Xs} : Finset ℕ), x = {X[0]} * {X[1]} * {X[2]} := by")
        w(f"{ind}  rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega), Finset.prod_pair (by omega)]; ring")
    Et=E if E else "1"
    mems="rcases hx with "+" | ".join(["rfl"]*len(X))
    simpmem="simp only [Finset.mem_insert, Finset.mem_singleton] at hx"
    hmems="rcases hh with "+" | ".join(["rfl"]*H.count(',')+["rfl"])
    w(f"{ind}have hres := class_merge (E := {Et}) (V := {prod(V)}) (u := {u}) (L := {Lv})")
    w(f"{ind}  ({Xs} : Finset ℕ) ({H} : Finset ℕ)")
    # hXp
    w(f"{ind}  (by intro x hx; {simpmem}; {mems} <;> assumption)")
    w(f"{ind}  ⟨{X[0]}, by simp⟩")
    if len(X)==1: w(f"{ind}  (by rw [Finset.card_singleton]; decide)")
    elif len(X)==2: w(f"{ind}  (by rw [Finset.card_pair (by omega)]; decide)")
    else: w(f"{ind}  (lt_of_le_of_lt Finset.card_le_three (by decide))")
    nH=H.count(',')+1
    rc_h="rcases hh with "+" | ".join(["rfl"]*nH)
    rc_h2="rcases hh' with "+" | ".join(["rfl"]*nH)
    w(f"{ind}  (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; {rc_h} <;> norm_num)")
    w(f"{ind}  (by intro h hh; simp only [Finset.mem_insert, Finset.mem_singleton] at hh; {rc_h} <;> norm_num)")
    w(f"{ind}  (by")
    w(f"{ind}    intro x hx h hh h' hh' hlt hdvd")
    w(f"{ind}    have hxB : {bound} ≤ x := by {simpmem}; {mems} <;> omega")
    w(f"{ind}    simp only [Finset.mem_insert, Finset.mem_singleton] at hh hh'")
    w(f"{ind}    have hpos : 0 < h' - h := by omega")
    w(f"{ind}    have hle := Nat.le_of_dvd hpos hdvd")
    w(f"{ind}    {rc_h} <;> {rc_h2} <;> omega)")
    w(f"{ind}  {pos_prod(V)}")
    w(f"{ind}  (by rw [hprod]; exact {cop_prod_prod(X,V)})")
    if E: w(f"{ind}  (by rw [hprod]; exact {cop_prod_prod(X,EL)})")
    else: w(f"{ind}  (Nat.coprime_one_right _)")
    if E: w(f"{ind}  {cop_prod_prod(V,EL)}")
    else: w(f"{ind}  (Nat.coprime_one_right _)")
    # hVs
    t=f"(cop_of_not_dvd h{V[0]} {notdvd_sprod(V[0],V)})"
    for y in V[1:]: t=f"(Nat.Coprime.mul_left {t} (cop_of_not_dvd h{y} {notdvd_sprod(y,V)}))"
    w(f"{ind}  (by rw [hsV]; exact {t})")
    w(f"{ind}  {cls(V)}")
    w(f"{ind}  (by rw [hsV, hPi])")
    w(f"{ind}  (by")
    w(f"{ind}    refine Finset.prod_primes_dvd _ ?_ ?_")
    w(f"{ind}    · intro x hx; {simpmem}; {mems} <;> exact Nat.prime_iff.1 (by assumption)")
    w(f"{ind}    · intro x hx; {simpmem}; {mems} <;> assumption)")
    # hsz
    w(f"{ind}  (by")
    w(f"{ind}    rw [hprod]")
    if len(X)==1:
        w(f"{ind}    omega)")
    elif len(X)==2:
        w(f"{ind}    have h1 : 5 * 5 ≤ {X[0]} * {X[1]} := Nat.mul_le_mul (by omega) (by omega)")
        w(f"{ind}    omega)")
    else:
        if len(EL)==1:
            w(f"{ind}    have h1 : 11 * 11 ≤ {X[0]} * {X[1]} := Nat.mul_le_mul (by omega) (by omega)")
            w(f"{ind}    have h2 : 11 * 11 * {EL[0]} ≤ {X[0]} * {X[1]} * {X[2]} := Nat.mul_le_mul h1 (by omega)")
            w(f"{ind}    omega)")
        elif len(EL)==2:
            w(f"{ind}    have h1 : {EL[0]} * {EL[1]} ≤ {X[1]} * {X[2]} := Nat.mul_le_mul (by omega) (by omega)")
            w(f"{ind}    have h2 : 11 * ({EL[0]} * {EL[1]}) ≤ {X[0]} * ({X[1]} * {X[2]}) := Nat.mul_le_mul (by omega) h1")
            w(f"{ind}    have h3 : {X[0]} * {X[1]} * {X[2]} = {X[0]} * ({X[1]} * {X[2]}) := by ring")
            w(f"{ind}    rw [h3]; omega)")
        else:
            w(f"{ind}    have h1 : 5 * 5 ≤ {X[0]} * {X[1]} := Nat.mul_le_mul (by omega) (by omega)")
            w(f"{ind}    have h2 : 5 * 5 * 5 ≤ {X[0]} * {X[1]} * {X[2]} := Nat.mul_le_mul h1 (by omega)")
            w(f"{ind}    omega)")
    w(f"{ind}obtain ⟨m, hm0, hm⟩ := hres")
    w(f"{ind}refine ⟨m, hm0, ?_⟩")
    w(f"{ind}have heq : {Et} * ((∏ x ∈ ({Xs} : Finset ℕ), x) * ({prod(V)})) = {prod(P)} := by rw [hprod]; ring")
    w(f"{ind}rw [heq] at hm; exact hm")
def rec(i,K,V,ind):
    if i<0: leaf(K,V,ind); return
    x=P[i]
    Vb=sorted(V,key=P.index)      # all larger than x
    Px=sprod(Vb)
    w(f"{ind}by_cases hK_{x} : {x} ∣ {Px}")
    w(f"{ind}· -- {x} merged")
    rec(i-1,K+[x],V,ind+"  ")
    w(f"{ind}· -- {x} stays")
    for j,y in enumerate(Vb):
        others=Vb[:j]+Vb[j+1:]
        cof=sprod(others)
        w(f"{ind}  have nd_{x}{y} : ¬ {x} ∣ {y} + 1 := fun h => hK_{x} (h.trans ⟨{cof}, by ring⟩)")
    rec(i-1,K,V+[x],ind+"  ")
# header
n=len(P)
w("import ClassHelp"); w(""); w("open ArithmeticFunction"); w(""); w("namespace A248008"); w("")
if "--helpers" in sys.argv:
    w("""lemma sigma_prime'' {x : ℕ} (hx : x.Prime) : sigma 1 x = x + 1 := by
  rw [sigma_one_apply, hx.sum_divisors]

lemma sigma_mul_prime {A y : ℕ} (hy : y.Prime) (hA : ¬ y ∣ A) :
    sigma 1 (A * y) = sigma 1 A * (y + 1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime ((hy.coprime_iff_not_dvd).2 hA).symm,
    sigma_one_apply (n := y), hy.sum_divisors]

lemma class_one {y : ℕ} (hy : y.Prime) (hy3 : y % 3 = 2) :
    ∀ z : ℕ, z.Prime → z ∣ y → z % 3 = 2 := by
  intro z hz hzd
  rw [(Nat.prime_dvd_prime_iff_eq hz hy).1 hzd]; exact hy3

lemma class_mul {A y : ℕ} (hA : ∀ z : ℕ, z.Prime → z ∣ A → z % 3 = 2) (hy : y.Prime)
    (hy3 : y % 3 = 2) : ∀ z : ℕ, z.Prime → z ∣ A * y → z % 3 = 2 := by
  intro z hz hzd
  rcases (hz.dvd_mul).1 hzd with h | h
  · exact hA z hz h
  · rw [(Nat.prime_dvd_prime_iff_eq hz hy).1 h]; exact hy3

lemma cop_of_not_dvd' {y A : ℕ} (hy : y.Prime) (h : ¬ y ∣ A) : Nat.Coprime y A :=
  (hy.coprime_iff_not_dvd).2 h

lemma not_dvd_mul_of' {y A B : ℕ} (hy : y.Prime) (hA : ¬ y ∣ A) (hB : ¬ y ∣ B) : ¬ y ∣ A * B :=
  fun h => ((hy.dvd_mul).1 h).elim hA hB

lemma prime_ne_dvd' {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (h : x ≠ y) : ¬ x ∣ y :=
  fun hd => h ((Nat.prime_dvd_prime_iff_eq hx hy).1 hd)
""")
w("set_option maxHeartbeats 40000000 in")
w("set_option maxRecDepth 4000 in")
hyps=" ".join(f"(h{x} : {x}.Prime)" for x in P)+" "+" ".join(f"(h{x}3 : {x} % 3 = 2)" for x in P)
order=" ".join(f"(h{P[i]}{P[i+1]} : {P[i]} < {P[i+1]})" for i in range(n-1))
w(f"theorem {name} {{{' '.join(P)} : ℕ}} {hyps}")
w(f"    (h{P[0]}2 : {P[0]} ≠ 2) {order} :")
w(f"    ∃ m : ℕ, 0 < m ∧ m + {prod(P)} ∣ sigma 1 (m * ({prod(P)})) := by")
ind="  "
w(f"{ind}have two_{P[0]} := h{P[0]}.two_le")
for x in P[1:]: w(f"{ind}have h{x}2 : {x} ≠ 2 := by omega")
w(f"{ind}have ge5_{P[0]} : 5 ≤ {P[0]} := by")
w(f"{ind}  by_contra h"); w(f"{ind}  rw [not_le] at h"); w(f"{ind}  interval_cases {P[0]} <;> omega")
for x in P: w(f"{ind}have o{x} := h{x}.odd_of_ne_two h{x}2")
for x in P[1:]:
    w(f"{ind}have ge11_{x} : 11 ≤ {x} := by obtain ⟨k, hk⟩ := o{x}; omega")
w(f"{ind}have big : ∀ {{x y : ℕ}}, x < y → Odd x → Odd y → 2 ≤ x → ¬ y ∣ x + 1 := by")
w(f"{ind}  intro x y hxy hx hy hx2 h")
w(f"{ind}  have := Nat.le_of_dvd (by omega) h")
w(f"{ind}  have hyx : y = x + 1 := by omega")
w(f"{ind}  obtain ⟨i, hi⟩ := hx"); w(f"{ind}  obtain ⟨j, hj⟩ := hy"); w(f"{ind}  omega")
for i,x in enumerate(P):
    for y in P[i+1:]:
        w(f"{ind}have nd_{y}{x} : ¬ {y} ∣ {x} + 1 := big (by omega) o{x} o{y} (by omega)")
for x in P: w(f"{ind}have nd_{x}{x} : ¬ {x} ∣ {x} + 1 := not_dvd_succ_self h{x}.two_le")
for x in P:
    w(f"{ind}obtain ⟨w{x}, hw{x}⟩ := six_dvd_succ h{x} h{x}2 h{x}3")
    w(f"{ind}have c6{x} := coprime_six h{x} h{x}2 h{x}3")
    w(f"{ind}have k2{x} : Nat.Coprime {x} 2 := cop_of_not_dvd h{x} (prime_ne_dvd h{x} Nat.prime_two h{x}2)")
rec(n-2,[],[top],ind)
w(""); w("end A248008"); w(""); w(f"#print axioms A248008.{name}")
open(out,'w').write("\n".join(L)+"\n")
print(len(L),"lines")

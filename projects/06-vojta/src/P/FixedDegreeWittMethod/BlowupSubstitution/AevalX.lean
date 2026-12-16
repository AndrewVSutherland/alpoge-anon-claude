module
public import P.FixedDegreeWittMethod.BlowupSubstitution.Shift

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section initInProof_5
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]

omit hp in
private theorem wittVectorEqCoeff_7 (x : WittVector p R) (n i : ℕ) :
    (WittVector.init n x).coeff i = if i < n then x.coeff i else 0 := by
  simp [WittVector.init, WittVector.select, WittVector.coeff_mk]

private theorem wittVectorIdentity_16 (a b : WittVector p R) (n : ℕ) :
    WittVector.verschiebung^[n] (a + b) =
      WittVector.verschiebung^[n] a + WittVector.verschiebung^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

private def wittVector_37 (n : ℕ) (x : WittVector p R) : WittVector p R :=
  WittVector.mk p fun i => x.coeff (i + n)

private theorem xEqWittVector (x : WittVector p R) (n : ℕ) :
    x = WittVector.init n x + WittVector.verschiebung^[n] (wittVector_37 n x) := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · rw [wittVectorEqCoeff_7]
    split_ifs with h
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, add_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + n := ⟨i - n, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, zero_add, wittVector_37, WittVector.coeff_mk]
  · intro k
    rw [wittVectorEqCoeff_7]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl

private theorem wittVectorEqCoeff_19 (x γ : WittVector p R) (n : ℕ) :
    (x + WittVector.verschiebung^[n] γ).coeff n = x.coeff n + γ.coeff 0 := by
  conv_lhs => rw [xEqWittVector x n]
  rw [add_assoc, ← wittVectorIdentity_16, WittVector.coeff_add_of_disjoint]
  · simp only [wittVectorEqCoeff_7, lt_irrefl, ↓reduceIte, zero_add]
    have := WittVector.iterate_verschiebung_coeff (wittVector_37 n x + γ) n 0
    rw [zero_add] at this
    rw [this, WittVector.add_coeff_zero, wittVector_37, WittVector.coeff_mk, zero_add]
  · intro k
    rw [wittVectorEqCoeff_7]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl

private theorem coeffIdentity_112 (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = a.coeff n + b.coeff n +
      (WittVector.init n a + WittVector.init n b).coeff n := by
  have hV := wittVectorIdentity_16 (wittVector_37 n a) (wittVector_37 n b) n
  have e : a + b = (WittVector.init n a + WittVector.init n b) +
      WittVector.verschiebung^[n] (wittVector_37 n a + wittVector_37 n b) := by
    conv_lhs => rw [xEqWittVector a n, xEqWittVector b n]
    rw [hV]; ring
  rw [e, wittVectorEqCoeff_19, WittVector.add_coeff_zero, wittVector_37, wittVector_37,
    WittVector.coeff_mk, WittVector.coeff_mk, zero_add]
  ring

private theorem coeffEqWittVector (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = (WittVector.init (n + 1) a + WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_add a b (n + 1))
  simp only [wittVectorEqCoeff_7, Nat.lt_succ_self, ↓reduceIte] at h
  exact h

private theorem coeffEqWittVector_2 (a b : WittVector p R) (n : ℕ) :
    (a * b).coeff n = (WittVector.init (n + 1) a * WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_mul a b (n + 1))
  simp only [wittVectorEqCoeff_7, Nat.lt_succ_self, ↓reduceIte] at h
  exact h

variable [CharP R p]

private theorem wittVectorEqCoeff_12 (t : R) (g : WittVector p R) (n : ℕ) :
    (WittVector.teichmuller p t * g).coeff n = t ^ p ^ n * g.coeff n := by
  induction n generalizing t g with
  | zero => simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  | succ n ih =>
    have hg := xEqWittVector g 1
    have h1 : WittVector.init 1 g = WittVector.teichmuller p (g.coeff 0) := by
      ext i
      rw [wittVectorEqCoeff_7]
      rcases i with _ | i
      · simp [WittVector.teichmuller_coeff_zero]
      · simp only [show ¬ (i + 1 < 1) by omega, ↓reduceIte]
        rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega)]
    have hF : WittVector.frobenius (WittVector.teichmuller p t) =
        WittVector.teichmuller p (t ^ p) := by
      ext i
      rw [WittVector.coeff_frobenius_charP]
      rcases i with _ | i
      · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
      · rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega),
          WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega), zero_pow hp.out.ne_zero]
    have key : WittVector.teichmuller p t * g = WittVector.teichmuller p (t * g.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (t ^ p) * wittVector_37 1 g) := by
      conv_lhs => rw [hg, h1]
      rw [mul_add, ← map_mul, Function.iterate_one, mul_comm (WittVector.teichmuller p t),
        ← WittVector.verschiebung_mul_frobenius, hF, mul_comm (wittVector_37 1 g)]
    rw [key, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ (n + 1)
      (by omega), zero_add, WittVector.verschiebung_coeff_succ, ih, wittVector_37,
      WittVector.coeff_mk, ← pow_mul, ← pow_succ']
    intro k
    rcases k with _ | k
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos p _ (k + 1) (by omega))

end initInProof_5

section Weights
variable {p : ℕ} {m : ℕ} {ι S : Type} [CommRing S]

private theorem zeroLe_4 (P : idealMvPowerSeries S fun _ : ι => m + 1) : HermiteCondition p m 0 P :=
  fun _ _ => Nat.zero_le _

private theorem HermiteCondition.mono {e e' : ℕ} {P : idealMvPowerSeries S fun _ : ι => m + 1} (h : e' ≤ e)
    (hP : HermiteCondition p m e P) : HermiteCondition p m e' P :=
  fun a ha => h.trans (hP a ha)

private theorem hermiteConditionGtAdd (e : ℕ) : HermiteCondition p m e (0 : idealMvPowerSeries S fun _ : ι => m + 1) := by
  simp [HermiteCondition]

private theorem HermiteCondition.add {e : ℕ} {P Q : idealMvPowerSeries S fun _ : ι => m + 1} (hP : HermiteCondition p m e P)
    (hQ : HermiteCondition p m e Q) : HermiteCondition p m e (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  · exact hP a h
  · exact hQ a h

private theorem HermiteCondition.mul {e e' : ℕ} {P Q : idealMvPowerSeries S fun _ : ι => m + 1} (hP : HermiteCondition p m e P)
    (hQ : HermiteCondition p m e' Q) : HermiteCondition p m (e + e') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)

private theorem HermiteCondition.pow {e : ℕ} {P : idealMvPowerSeries S fun _ : ι => m + 1} (hP : HermiteCondition p m e P) (n : ℕ) :
    HermiteCondition p m (n * e) (P ^ n) := by
  induction n with
  | zero => simpa using zeroLe_4 (p := p) (1 : idealMvPowerSeries S fun _ : ι => m + 1)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP

private theorem HermiteCondition.pivotInProof {e : ℕ} (Q : idealMvPowerSeries S fun _ : ι => m + 1) {P : idealMvPowerSeries S fun _ : ι => m + 1}
    (hP : HermiteCondition p m e P) : HermiteCondition p m e (Q * P) := by
  simpa using (zeroLe_4 (p := p) Q).mul hP

private theorem HermiteCondition.zXCondition {e : ℕ} {P : idealMvPowerSeries S fun _ : ι => m + 1} (hP : HermiteCondition p m e P)
    (Q : idealMvPowerSeries S fun _ : ι => m + 1) : HermiteCondition p m e (P * Q) := by
  simpa using hP.mul (zeroLe_4 (p := p) Q)

private theorem sumMembership_6 {α : Type} {e : ℕ} (s : Finset α) (f : α → idealMvPowerSeries S fun _ : ι => m + 1)
    (h : ∀ i ∈ s, HermiteCondition p m e (f i)) : HermiteCondition p m e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hermiteConditionGtAdd (p := p) (m := m) (ι := ι) (S := S) e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem addGt_23 (v : elimInr fun _ : ι => m + 1) :
    HermiteCondition p m (depInProof_2 p m v.1.2) (X v : idealMvPowerSeries S fun _ : ι => m + 1) := by
  intro a ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [Finsupp.weight_apply]

variable (p m) in
private def evalIff : (idealMvPowerSeries S fun _ : ι => m + 1) →ₐ[S] Polynomial (idealMvPowerSeries S fun _ : ι => m + 1) :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ depInProof_2 p m v.1.2

private theorem evalIffEqPolynomial (u : elimInr (fun _ : ι => m + 1) →₀ ℕ) (a : S) :
    evalIff p m (monomial u a) = Polynomial.C (monomial u a) *
      Polynomial.X ^ Finsupp.weight (fun v => depInProof_2 p m v.1.2) u := by
  rw [evalIff, aeval_monomial, monomial_eq]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum, map_mul, map_prod, map_pow, smul_eq_mul]
  rw [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, mul_assoc]
  congr 3
  exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _

private theorem aevalEqHomogeneousComponent (P : idealMvPowerSeries S fun _ : ι => m + 1) (d : ℕ) :
    (evalIff p m P).coeff d = weightedHomogeneousComponent (fun v => depInProof_2 p m v.1.2) d P := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [evalIffEqPolynomial, Polynomial.coeff_C_mul_X_pow, weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial _ _ _ rfl))]
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, hP, hQ, map_add]

private theorem polynomialIff_3 (e : ℕ) (P : idealMvPowerSeries S fun _ : ι => m + 1) :
    HermiteCondition p m e P ↔ (Polynomial.X : Polynomial (idealMvPowerSeries S fun _ : ι => m + 1)) ^ e ∣ evalIff p m P := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  simp_rw [aevalEqHomogeneousComponent]
  constructor
  · intro h d hd
    ext a
    rw [coeff_weightedHomogeneousComponent]
    split_ifs with ha
    · by_contra hNeInProof
      exact absurd (h a (mem_support_iff.2 (by simpa using hNeInProof))) (by omega)
    · simp
  · intro h a ha
    by_contra hlt
    have h0 := congrArg (fun P : idealMvPowerSeries S (fun _ : ι => m + 1) => P.coeff a) (h _ (Nat.lt_of_not_le hlt))
    simp only [coeff_weightedHomogeneousComponent, ite_true] at h0
    exact (mem_support_iff.1 ha) (by simpa using h0)

end Weights

section Taylor
private theorem evalMemMul_2 {A B ι : Type} [CommRing A] [CommRing B] [Fintype ι] (f : A →+* B)
    (x δ : ι → B) (I : Ideal B) (hδ : ∀ l, δ l ∈ I) (F : MvPolynomial ι A) :
    eval₂ f (x + δ) F - eval₂ f x F - ∑ l, eval₂ f x (pderiv l F) * δ l ∈ I * I := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    have e : eval₂ f (x + δ) (P + Q) - eval₂ f x (P + Q) - ∑ l, eval₂ f x (pderiv l (P + Q)) * δ l
        = (eval₂ f (x + δ) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * δ l) +
          (eval₂ f (x + δ) Q - eval₂ f x Q - ∑ l, eval₂ f x (pderiv l Q) * δ l) := by
      simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e]; exact Ideal.add_mem _ hP hQ
  | mul_X P n hP =>
    set T := eval₂ f (x + δ) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * δ l with hT
    have hsum : ∑ l, eval₂ f x (pderiv l (P * X n)) * δ l =
        (∑ l, eval₂ f x (pderiv l P) * δ l) * x n + eval₂ f x P * δ n := by
      have h1 : ∀ l, eval₂ f x (pderiv l (P * X n)) * δ l =
          eval₂ f x (pderiv l P) * δ l * x n +
            eval₂ f x P * (eval₂ f x (pderiv l (X n)) * δ l) := by
        intro l; rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X]; ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; rw [pderiv_X_of_ne (Ne.symm hb)]; simp
      · simp
    have e : eval₂ f (x + δ) (P * X n) - eval₂ f x (P * X n) -
        ∑ l, eval₂ f x (pderiv l (P * X n)) * δ l =
          T * x n + (eval₂ f (x + δ) P - eval₂ f x P) * δ n := by
      rw [hsum, hT]; simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hP) (Ideal.mul_mem_mul ?_ (hδ n))
    have hs : ∑ l, eval₂ f x (pderiv l P) * δ l ∈ I :=
      Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hδ l)
    have : eval₂ f (x + δ) P - eval₂ f x P = T + ∑ l, eval₂ f x (pderiv l P) * δ l := by
      rw [hT]; ring
    rw [this]; exact Ideal.add_mem _ (Ideal.mul_le_right hP) hs

end Taylor

section Main

variable {p : ℕ} [hp : Fact p.Prime] {m : ℕ} {S κ : Type} [CommRing S] [CharP S p]

private def SubgroupEquivBoxPminData (c : ℕ) (h : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) : Prop :=
  ∀ i, HermiteCondition p m (c * p ^ i) (h.coeff i)

private theorem wittVectorIff_2 (c : ℕ) (h : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) :
    SubgroupEquivBoxPminData c h ↔ ∃ g, WittVector.map (evalIff p m).toRingHom h =
      WittVector.teichmuller p (Polynomial.X ^ c) * g := by
  constructor
  · intro hh
    choose g hg using fun i => (polynomialIff_3 _ _).1 (hh i)
    refine ⟨WittVector.mk p g, ?_⟩
    ext n
    rw [WittVector.map_coeff, wittVectorEqCoeff_12, WittVector.coeff_mk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hg n, pow_mul]
  · rintro ⟨g, hg⟩ i
    rw [polynomialIff_3]
    have hc := congrArg (fun y => y.coeff i) hg
    simp only [WittVector.map_coeff, wittVectorEqCoeff_12, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hc
    rw [hc, ← pow_mul]
    exact dvd_mul_right _ _

private theorem SubgroupEquivBoxPminData.add {c : ℕ} {a b : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)} (ha : SubgroupEquivBoxPminData c a)
    (hb : SubgroupEquivBoxPminData c b) : SubgroupEquivBoxPminData c (a + b) := by
  obtain ⟨g, hg⟩ := (wittVectorIff_2 c a).1 ha
  obtain ⟨g', hg'⟩ := (wittVectorIff_2 c b).1 hb
  exact (wittVectorIff_2 c _).2 ⟨g + g', by rw [map_add, hg, hg', mul_add]⟩

private theorem SubgroupEquivBoxPminData.pivotInProof {c : ℕ} {a : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)} (ha : SubgroupEquivBoxPminData c a)
    (y : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) : SubgroupEquivBoxPminData c (y * a) := by
  obtain ⟨g, hg⟩ := (wittVectorIff_2 c a).1 ha
  exact (wittVectorIff_2 c _).2 ⟨WittVector.map (evalIff p m).toRingHom y * g, by rw [map_mul, hg]; ring⟩

private theorem SubgroupEquivBoxPminData.mul {c d : ℕ} {a b : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)} (ha : SubgroupEquivBoxPminData c a)
    (hb : SubgroupEquivBoxPminData d b) : SubgroupEquivBoxPminData (c + d) (a * b) := by
  obtain ⟨g, hg⟩ := (wittVectorIff_2 c a).1 ha
  obtain ⟨g', hg'⟩ := (wittVectorIff_2 d b).1 hb
  refine (wittVectorIff_2 _ _).2 ⟨g * g', ?_⟩
  rw [map_mul, hg, hg', pow_add, map_mul]
  ring

omit [CharP S p] hp in
private theorem wittVectorInit {c n : ℕ} {x : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)}
    (h : ∀ i < n, HermiteCondition p m (c * p ^ i) (x.coeff i)) : SubgroupEquivBoxPminData c (WittVector.init n x) := by
  intro i
  rw [wittVectorEqCoeff_7]
  split_ifs with hi
  · exact h i hi
  · exact hermiteConditionGtAdd _

omit [CharP S p] hp in
private theorem powLeDep_3 {i n : ℕ} (h : i ≤ n) : (m + 1 - n) * p ^ i ≤ depInProof_2 p m i := by
  rw [depInProof_2, mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

omit [CharP S p] hp in
private theorem depEqPow_3 (n : ℕ) : depInProof_2 p m n = (m + 1 - n) * p ^ n := by
  rw [depInProof_2, mul_comm]

omit [CharP S p] hp in
private theorem powLeDep_4 {i j : ℕ} (h : i < j) : (m + 2 - j) * p ^ i ≤ depInProof_2 p m i :=
  le_trans (Nat.mul_le_mul_right _ (by omega : m + 2 - j ≤ m + 1 - (j - 1)))
    (powLeDep_3 (n := j - 1) (by omega))

omit [CharP S p] in
private theorem depLePow_8 {j : ℕ} (hj : j ≤ m) :
    depInProof_2 p m j + 1 ≤ (m + 2 - j) * p ^ j := by
  have h1 : m + 2 - j = (m + 1 - j) + 1 := by omega
  have h2 := Nat.one_le_pow j p hp.out.pos
  rw [h1, add_mul, one_mul, depInProof_2, mul_comm]
  omega

omit [CharP S p] in
private theorem depLePow_7 {j : ℕ} (hj : j ≤ m) :
    depInProof_2 p m j + 1 ≤ ((m + 1 - j) + (m + 1 - j)) * p ^ j :=
  (depLePow_8 hj).trans (Nat.mul_le_mul_right _ (by omega))

variable (p m S κ) in
private def powerSeriesDualNumber : Ideal (WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) where
  carrier := {h | ∀ i, HermiteCondition p m (depInProof_2 p m i) (h.coeff i)}
  add_mem' {a b} ha hb n := by
    rw [coeffEqWittVector]
    have hs := (wittVectorInit (c := m + 1 - n) (n := n + 1) (x := a)
      fun i hi => (ha i).mono (powLeDep_3 (n := n) (by omega))).add
      (wittVectorInit (c := m + 1 - n) (n := n + 1) (x := b)
        fun i hi => (hb i).mono (powLeDep_3 (n := n) (by omega)))
    exact (hs n).mono (depEqPow_3 n).le
  zero_mem' n := by rw [WittVector.zero_coeff]; exact hermiteConditionGtAdd _
  smul_mem' y a ha n := by
    rw [smul_eq_mul, coeffEqWittVector_2]
    have hs := (wittVectorInit (c := m + 1 - n) (n := n + 1) (x := a)
      fun i hi => (ha i).mono (powLeDep_3 (n := n) (by omega))).pivotInProof
        (WittVector.init (n + 1) y)
    exact (hs n).mono (depEqPow_3 n).le

private theorem aMembership_25 {a : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)}
    (ha : ∀ j ≤ m, HermiteCondition p m (depInProof_2 p m j + 1) (a.coeff j)) : a ∈ powerSeriesDualNumber p m S κ := by
  intro i
  by_cases hi : i ≤ m
  · exact (ha i hi).mono (Nat.le_succ _)
  · rw [depEqPow_3, show m + 1 - i = 0 by omega, zero_mul]; exact zeroLe_4 _

private theorem depWittVector_2 {a b : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)}
    (ha : a ∈ powerSeriesDualNumber p m S κ) (hb : b ∈ powerSeriesDualNumber p m S κ) {j : ℕ} (hj : j ≤ m) :
    HermiteCondition p m (depInProof_2 p m j + 1) ((WittVector.init j a + WittVector.init j b).coeff j) := by
  have hl := fun i (hi : i < j) => powLeDep_4 (p := p) (m := m) hi
  have hs := (wittVectorInit (c := m + 2 - j) (n := j) (x := a) fun i hi => (ha i).mono (hl i hi)).add
    (wittVectorInit fun i hi => (hb i).mono (hl i hi))
  exact (hs j).mono (depLePow_8 hj)

private theorem depCoeff {a b : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)}
    (ha : a ∈ powerSeriesDualNumber p m S κ) (hb : b ∈ powerSeriesDualNumber p m S κ) {j : ℕ} (hj : j ≤ m) :
    HermiteCondition p m (depInProof_2 p m j + 1) ((a + b).coeff j - (a.coeff j + b.coeff j)) := by
  rw [coeffIdentity_112, add_sub_cancel_left]
  exact depWittVector_2 ha hb hj

variable (p m S κ) in
private def idealWittVector : Ideal (WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) where
  carrier := {h | ∀ j ≤ m, HermiteCondition p m (depInProof_2 p m j + 1) (h.coeff j)}
  add_mem' {a b} ha hb j hj := by
    rw [coeffIdentity_112]
    exact ((ha j hj).add (hb j hj)).add (depWittVector_2 (aMembership_25 ha) (aMembership_25 hb) hj)
  zero_mem' j _ := by rw [WittVector.zero_coeff]; exact hermiteConditionGtAdd _
  smul_mem' y a ha j hj := by
    have ha' := aMembership_25 ha
    rw [smul_eq_mul, xEqWittVector a j, mul_add, mul_comm y (WittVector.verschiebung^[j] _),
      WittVector.iterate_verschiebung_mul_left, wittVectorEqCoeff_19, WittVector.mul_coeff_zero]
    have hl := fun i (hi : i < j) => powLeDep_4 (p := p) (m := m) hi
    have hs := (wittVectorInit (c := m + 2 - j) (n := j) (x := a)
      fun i hi => (ha' i).mono (hl i hi)).pivotInProof y
    refine ((hs j).mono (depLePow_8 hj)).add (HermiteCondition.zXCondition ?_ _)
    simpa [wittVector_37] using ha j hj

private theorem depCoeff_2 (A : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1))
    {δ : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)} (hδ : δ ∈ powerSeriesDualNumber p m S κ) {j : ℕ} (hj : j ≤ m) :
    HermiteCondition p m (depInProof_2 p m j + 1) ((A * δ).coeff j - A.coeff 0 ^ p ^ j * δ.coeff j) := by
  have hA : A * δ = WittVector.init 1 A * δ + WittVector.verschiebung^[1] (wittVector_37 1 A) * δ := by
    rw [← add_mul, ← xEqWittVector]
  have hT : WittVector.init 1 A = WittVector.teichmuller p (A.coeff 0) := by
    ext i
    rw [wittVectorEqCoeff_7]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [WittVector.teichmuller_coeff_zero]
    · rw [ite_eq_right_iff.2 (by omega), WittVector.teichmuller_coeff_pos _ _ _ hi]
  have h1 := depCoeff ((powerSeriesDualNumber p m S κ).mul_mem_left (WittVector.init 1 A) hδ)
    ((powerSeriesDualNumber p m S κ).mul_mem_left (WittVector.verschiebung^[1] (wittVector_37 1 A)) hδ) hj
  rw [← hA, hT, wittVectorEqCoeff_12] at h1
  have h2 : HermiteCondition p m (depInProof_2 p m j + 1)
      ((WittVector.verschiebung^[1] (wittVector_37 1 A) * δ).coeff j) := by
    rw [WittVector.iterate_verschiebung_mul_left]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ (by omega)]
      exact hermiteConditionGtAdd _
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, coeffEqWittVector_2]
      have hF : SubgroupEquivBoxPminData (p * (m + 1 - j'))
          (WittVector.init (j' + 1) (WittVector.frobenius^[1] δ)) := by
        refine wittVectorInit fun i hi => ?_
        rw [WittVector.iterate_frobenius_coeff]
        refine ((hδ i).pow (p ^ 1)).mono ?_
        simp only [depEqPow_3, pow_one]
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      have hs := hF.pivotInProof (WittVector.init (j' + 1) (wittVector_37 1 A))
      refine (hs j').mono ?_
      have h2 := Nat.one_le_pow (j' + 1) p hp.out.pos
      have h3 : m + 1 - j' = (m + 1 - (j' + 1)) + 1 := by omega
      rw [depEqPow_3, show p * (m + 1 - j') * p ^ j' = (m + 1 - j') * p ^ (j' + 1) by ring, h3,
        add_mul, one_mul]
      omega
  convert h1.add h2 using 1
  ring

private theorem mulMembership_21 {a b : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)}
    (ha : a ∈ powerSeriesDualNumber p m S κ) (hb : b ∈ powerSeriesDualNumber p m S κ) : a * b ∈ idealWittVector p m S κ := by
  intro j hj
  rw [coeffEqWittVector_2]
  have hs := (wittVectorInit (c := m + 1 - j) (n := j + 1) (x := a)
      fun i hi => (ha i).mono (powLeDep_3 (n := j) (by omega))).mul
    (wittVectorInit (c := m + 1 - j) (n := j + 1) (x := b)
      fun i hi => (hb i).mono (powLeDep_3 (n := j) (by omega)))
  exact (hs j).mono (depLePow_7 hj)

private theorem depMemCoeff {α : Type} (s : Finset α)
    (u : α → WittVector p (idealMvPowerSeries S fun _ : κ => m + 1))
    (hu : ∀ a, u a ∈ powerSeriesDualNumber p m S κ) {j : ℕ} (hj : j ≤ m) :
    HermiteCondition p m (depInProof_2 p m j + 1) ((∑ a ∈ s, u a).coeff j - ∑ a ∈ s, (u a).coeff j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hermiteConditionGtAdd (p := p) (m := m) (S := S) (ι := κ) _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h := depCoeff (b := ∑ b ∈ s, u b) (hu a) (Ideal.sum_mem _ fun b _ => hu b) hj
    convert h.add ih using 1
    ring

end Main

theorem aevalX : PrimeCharPCondition_4 := by
  intro p _ m S ι κ _ _ _ _ x J
  have hAddStrictBound_4 : ∀ {ι' : Type} (J' : ι' → κ → S) (l : ι') (j : ℕ) (hj : j < m + 1),
      natDegreeNeEval p m J' (X ⟨(l, j), hj⟩) = ∑ k, C (J' l k ^ p ^ j) * X ⟨(k, j), hj⟩ :=
    fun _ _ _ _ => aeval_X _ _
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨l, j⟩, hj⟩
    have hjm : j ≤ m := by simp only at hj; omega
    dsimp only
    rw [add_sub_cancel_left]
    have hu : ∀ k, WittVector.teichmuller p (C (J l k)) * aevalIdentity p (fun _ : κ => m + 1) S k ∈
        powerSeriesDualNumber p m S κ := by
      intro k i
      rw [wittVectorEqCoeff_12]
      simp only [aevalIdentity, WittVector.coeff_mk]
      split_ifs with hi
      · exact HermiteCondition.pivotInProof _ (addGt_23 (p := p) ⟨(k, i), hi⟩)
      · rw [mul_zero]; exact hermiteConditionGtAdd _
    have hc : ∀ k, (WittVector.teichmuller p (C (J l k)) * aevalIdentity p (fun _ : κ => m + 1) S k).coeff j =
        C (J l k ^ p ^ j) * X ⟨(k, j), hj⟩ := fun k => by
      rw [wittVectorEqCoeff_12]; simp [aevalIdentity, WittVector.coeff_mk, hjm, map_pow]
    rw [hAddStrictBound_4, ← Finset.sum_congr rfl fun k _ => hc k]
    exact depMemCoeff _ _ hu hjm
  · intro x' hx' μ f
    rintro ⟨⟨i, j⟩, hj⟩
    have hjm : j ≤ m := by simp only at hj; omega
    dsimp only
    set δ : ι → WittVector p (idealMvPowerSeries S fun _ : κ => m + 1) := fun l => x' l - WittVector.map C (x l)
    have hδ : ∀ l, δ l ∈ powerSeriesDualNumber p m S κ := by
      intro l i'
      by_cases hi : i' < m + 1
      · have h := hx' ⟨(l, i'), hi⟩
        have hL : HermiteCondition p m (depInProof_2 p m i') (natDegreeNeEval p m J (X ⟨(l, i'), hi⟩)) := by
          rw [hAddStrictBound_4]
          exact sumMembership_6 _ _ fun k _ => HermiteCondition.pivotInProof _ (addGt_23 (p := p) ⟨(k, i'), hi⟩)
        have h2 := (h.mono (Nat.le_succ _)).add hL
        simpa [δ] using h2
      · rw [depEqPow_3, show m + 1 - i' = 0 by omega, zero_mul]; exact zeroLe_4 _
    have hWittVectorIdentity_4 : x' = (fun l => WittVector.map C (x l)) + δ := funext fun l => by simp [δ]
    have logHeightLeFinrank : ∀ G : MvPolynomial ι (WittVector p S),
        eval₂ (WittVector.map (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1))
          (fun l => WittVector.map C (x l)) G =
          WittVector.map C (eval x G) := fun G => by
      rw [show eval x G = eval₂ (RingHom.id _) x G from rfl, eval₂_comp_left]
      simp [Function.comp_def]
    have hT := evalMemMul_2 (WittVector.map C) (fun l => WittVector.map C (x l)) δ
      (powerSeriesDualNumber p m S κ) hδ (f i)
    rw [← hWittVectorIdentity_4] at hT
    simp only [logHeightLeFinrank] at hT
    have hT2Impl := Ideal.mul_le.2 (fun a ha b hb => mulMembership_21 ha hb) hT
    set A : ι → WittVector p (idealMvPowerSeries S fun _ : κ => m + 1) :=
      fun l => WittVector.map C (eval x (pderiv l (f i))) with hAEqAdd
    set E := eval₂ (WittVector.map C) x' (f i) - WittVector.map C (eval x (f i)) - ∑ l, A l * δ l
      with hBallIdentity_2
    have hclosedInProof : ∑ l, A l * δ l ∈ powerSeriesDualNumber p m S κ :=
      Ideal.sum_mem _ fun l _ => (powerSeriesDualNumber p m S κ).mul_mem_left _ (hδ l)
    have n1 := depCoeff hclosedInProof (aMembership_25 hT2Impl) hjm
    have n2Impl := hT2Impl j hjm
    have toNNRealSubmodule := depMemCoeff Finset.univ (fun l => A l * δ l)
      (fun l => (powerSeriesDualNumber p m S κ).mul_mem_left _ (hδ l)) hjm
    have powBoundInProof_3 := fun l => depCoeff_2 (A l) (hδ l) hjm
    have addLePow := fun l => HermiteCondition.pivotInProof ((A l).coeff 0 ^ p ^ j) (hx' ⟨(l, j), hj⟩)
    have hfin :
        natDegreeNeEval p m (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k) (X ⟨(i, j), hj⟩) =
        ∑ l, (A l).coeff 0 ^ p ^ j * natDegreeNeEval p m J (X ⟨(l, j), hj⟩) := by
      rw [hAddStrictBound_4]
      simp only [hAddStrictBound_4, hAEqAdd, WittVector.map_coeff]
      simp_rw [sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul, map_pow]; ring
    have hD : eval₂ (WittVector.map C) x' (f i) - WittVector.map C (eval x (f i)) =
        ∑ l, A l * δ l + E := by rw [hBallIdentity_2]; ring
    rw [hD, hfin]
    convert (((n1.add n2Impl).add toNNRealSubmodule).add (sumMembership_6 Finset.univ _ fun l _ => powBoundInProof_3 l)).add
      (sumMembership_6 Finset.univ _ fun l _ => addLePow l) using 1
    simp only [mul_sub, Finset.sum_sub_distrib, δ]; ring

end Arithmetic.V.GrowthSteps

module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition
public import P.EffectiveVojtaInequality.WittTaylorExpansion.Submodule
public import P.EffectiveVojtaInequality.WittTaylorExpansion.SubmoduleMemMap
public import P.EffectiveVojtaInequality.WittTaylorExpansion.Submodule2

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V.UniformlyEncardCondition Polynomial

section Bounds

private theorem addBound_28 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega : b + 2 ≠ 0) (b + 2)).trans (hG.2 b)

private theorem powBoundInProof_1956 {G : ℕ → ℕ} (hG : ValuationCondition G) {b : ℕ} (hb : 1 ≤ b) :
    b ^ 3 + 6 * b ^ 2 + 12 * b + 8 ≤ G b :=
  calc b ^ 3 + 6 * b ^ 2 + 12 * b + 8 = (b + 2) ^ 3 := by ring
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega : 3 ≤ b + 2)
    _ ≤ G b := hG.2 b

private theorem addBound_158 {G G' : ℕ → ℕ} (hG : Lift G G') {N M n k c₂ c₄ : ℕ}
    (h₂ : c₂ ≤ G (N + 2 + n)) (h₄ : c₄ ≤ G (1 + (1 + M * c₂ + M * (N + 2)) + n)) :
    c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G' (N + M + n + k) := by
  obtain ⟨filterInProof_55, hlift⟩ := hG
  set b := N + M + n + k with hb
  have hb₂ := addBound_28 filterInProof_55 b
  have hA := addBound_28 filterInProof_55 (G b)
  have hc₂ : c₂ ≤ G (G b) := h₂.trans (filterInProof_55.1 (by omega))
  have hPowDvdAdd : 1 + (1 + M * c₂ + M * (N + 2)) + n ≤ G (G (G b)) := by
    have hM : M ≤ G (G b) := by omega
    have hN : N + 2 ≤ G (G b) := by omega
    calc 1 + (1 + M * c₂ + M * (N + 2)) + n
        ≤ 1 + (1 + G (G b) * G (G b) + G (G b) * G (G b)) + G (G b) := by
          gcongr; omega
      _ ≤ G (G (G b)) := by nlinarith [powBoundInProof_1956 filterInProof_55 (show 1 ≤ G (G b) by omega)]
  have hB := addBound_28 filterInProof_55 (G (G b))
  have hC := addBound_28 filterInProof_55 (G (G (G b)))
  have hc₄ : c₄ ≤ G (G (G (G b))) := h₄.trans (filterInProof_55.1 hPowDvdAdd)
  have hidImpl : id ≤ G := fun x => (Nat.le_add_right x 2).trans (addBound_28 filterInProof_55 x)
  have hk : k ≤ G (G (G (G b))) := by omega
  have hN : N + 2 + 1 ≤ G (G (G (G b))) := by omega
  calc c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) = (N + 2 + 1) * (c₄ * k + 1) + (c₄ * k + 1) := by
        ring
    _ ≤ G (G (G (G b))) * (G (G (G (G b))) * G (G (G (G b))) + 1) +
        (G (G (G (G b))) * G (G (G (G b))) + 1) := by gcongr
    _ ≤ G (G (G (G (G b)))) := by
        nlinarith [powBoundInProof_1956 filterInProof_55 (show 1 ≤ G (G (G (G b))) by omega)]
    _ = G^[5] b := rfl
    _ ≤ G^[94] (G^[5] b) := Function.id_le_iterate_of_id_le hidImpl 94 _
    _ = G^[99] b := (Function.iterate_add_apply G 94 5 b).symm
    _ ≤ G' b := hlift b

end Bounds

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem gcongrInProof_6 (hL : PrimeCharPCondition_2) {c c' : ℝ} {a : WittVector p S}
    (h : OfEquivEquivCondition p K n x c a) (hc : c ≤ c') : OfEquivEquivCondition p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
    gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem gcongrInProof_2 (hL : PrimeCharPCondition_2) {c c' : ℕ} {a : WittVector p S}
    (h : OfEquivEquivCondition p K n x c a) (hc : c ≤ c') : OfEquivEquivCondition p K n x c' a :=
  gcongrInProof_6 hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem wittVector_12 (c : ℝ) : OfEquivEquivCondition p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem castOne (hL : PrimeCharPCondition_2) (l : η) : OfEquivEquivCondition p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

private theorem wittVector_27 (hL : PrimeCharPCondition_2) (c : ℕ) (m : ℤ) :
    OfEquivEquivCondition p K n x c (m : WittVector p S) :=
  gcongrInProof_6 hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem arithmeticFixedDegree (hL : PrimeCharPCondition_2) {c : ℕ} {a b : WittVector p S}
    (ha : OfEquivEquivCondition p K n x c a) (hb : OfEquivEquivCondition p K n x c b) : OfEquivEquivCondition p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem arithmeticFixedDegree_4 (hL : PrimeCharPCondition_2) {c : ℕ} {a : WittVector p S}
    (ha : OfEquivEquivCondition p K n x c a) : OfEquivEquivCondition p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem lenInProof (hL : PrimeCharPCondition_2) {c c' : ℕ} {a b : WittVector p S}
    (ha : OfEquivEquivCondition p K n x c a) (hb : OfEquivEquivCondition p K n x c' b) : OfEquivEquivCondition p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem sumMembership_4 (hL : PrimeCharPCondition_2) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S) (h : ∀ i ∈ s, OfEquivEquivCondition p K n x c (f i)) :
    OfEquivEquivCondition p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (OfEquivEquivCondition p K n x c) (fun _ _ => arithmeticFixedDegree hL) (wittVector_12 _) h

private theorem wittVectorSucc (hL : PrimeCharPCondition_2) {c : ℕ} {a : WittVector p S} (ha : OfEquivEquivCondition p K n x c a)
    (m : ℕ) : OfEquivEquivCondition p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using wittVector_27 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact lenInProof hL ih ha

private theorem evalInProof_3 (hL : PrimeCharPCondition_2) {c D : ℕ} (q : (WittVector p S)[X]) (θ : WittVector p S)
    (hq : ∀ m, OfEquivEquivCondition p K n x c (q.coeff m)) (hθ : OfEquivEquivCondition p K n x c θ) (hD : q.natDegree ≤ D) :
    OfEquivEquivCondition p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine sumMembership_4 hL _ _ fun m hm =>
    gcongrInProof_2 hL (lenInProof hL (hq m) (wittVectorSucc hL hθ m)) ?_
  have hm' : m + 1 ≤ D + 1 := Finset.mem_range.1 hm
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ hm'

omit [CharP K p] in
private theorem wittVectorTeichmuller_2 {c : ℝ} {a : WittVector p S} (h : OfEquivEquivCondition p K n x c a) :
    OfEquivEquivCondition p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]; exact Submodule.zero_mem _

end Laws

section Roots
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem wittVectorEqCoeff_9 {R : Type} [CommRing R] (a : WittVector p R) :
    WittVector.constantCoeff a = a.coeff 0 := rfl

private theorem coeffIdentity_31 {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← wittVectorEqCoeff_9, map_pow, wittVectorEqCoeff_9]

private abbrev proj (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev wittVector_3 : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem coeffEqProj (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (proj i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem wIdentity_3 {a b : WittVector p (Fin N → Ω)} (h : ∀ i, proj i a = proj i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [coeffEqProj, coeffEqProj, h]

private theorem projEqA (i : Fin N) (a : WittVector p Ω) : proj i (wittVector_3 a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem projIdentity_9 (i : Fin N) (f : Fin N → WittVector p Ω) :
    proj i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem projEqEval (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    proj i ((q.map wittVector_3).eval t) = q.eval (proj i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (proj (p := p) (Ω := Ω) i).comp (wittVector_3 (p := p) (Ω := Ω) (N := N)) = RingHom.id _ :=
    RingHom.ext (projEqA i)
  rw [this, Polynomial.map_id]

private theorem evalIdentity_76 (q : (WittVector p Ω)[X]) {a b : WittVector p Ω}
    (h : a.coeff 0 = b.coeff 0) : (q.eval a).coeff 0 = (q.eval b).coeff 0 := by
  have ha : (q.eval a).coeff 0 = (q.map WittVector.constantCoeff).eval (a.coeff 0) := by
    rw [eval_map, ← wittVectorEqCoeff_9 a, eval₂_at_apply]; rfl
  have hb : (q.eval b).coeff 0 = (q.map WittVector.constantCoeff).eval (b.coeff 0) := by
    rw [eval_map, ← wittVectorEqCoeff_9 b, eval₂_at_apply]; rfl
  rw [ha, hb, h]

private theorem wittVectorEqCoeff_8 {M : ℕ} (c : Fin (M + 1) → WittVector p Ω)
    (I : WittVector p (Fin N → Ω)) (i : Fin N) :
    (∑ j : Fin (M + 1), wittVector_3 (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← wittVectorEqCoeff_9, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, wittVectorEqCoeff_9, wittVectorEqCoeff_9,
    WittVector.map_coeff]
  rfl

end Roots

private theorem sumEqZ {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F)
    (ht : t ≠ 0) (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) :
    ∑ j : Fin (M + 1), c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring

theorem liftCondition_36 : LiftCondition_83 := by
  intro G G' hG hR N M n k hn
  have hL := monotoneWittVector
  obtain ⟨c₂, hWittVector_22, hc₂⟩ := hR N 2 n
  obtain ⟨c₄, hWittVector_24, hc₄⟩ := hR 1 (1 + M * c₂ + M * (N + 2)) n
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), addBound_158 hG hWittVector_22 hWittVector_24,
    Nat.succ_pos _, ?_⟩
  intro p hp K hK hKpImpl η ζ Ω mvPowerSeriesPderiv hKInclusion_2 x ε Z a R y hw hx hZImpl aevalCoeff_5 hy
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have hCoeffLeN : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, hvImpl⟩ : ∃ v : Fin N → Ω, v = fun i => (expBound ε i).coeff 0 := ⟨_, rfl⟩
  have hMulIdentity_28 : ∀ i, v i = d i * e i := fun i => by
    simp only [hvImpl, hd, he, expBound, ← hg, WittVector.mul_coeff_zero]
  have hv0Impl : ∀ i, v i ≠ 0 := fun i => by rw [hvImpl]; exact hw i
  have hd0Impl : ∀ i, d i ≠ 0 := fun i => by
    have h := hv0Impl i; rw [hMulIdentity_28 i] at h; exact left_ne_zero_of_mul h
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    have h := hv0Impl i; rw [hMulIdentity_28 i] at h; exact right_ne_zero_of_mul h
  obtain ⟨u₀, minimalPeriodInProof⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, minimalPeriodInProof]; exact mul_inv_cancel₀ (hv0Impl i)
  have hcoefImpl : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, OfEquivEquivCondition p K n F ((1 : ℕ) : ℝ) (wittVector_3 (x l))) →
        ∀ m, OfEquivEquivCondition p K n F ((1 : ℕ) : ℝ) ((g.map wittVector_3).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · have h1 : g.coeff N = 1 := by have h := hgm.coeff_natDegree; rwa [hCoeffLeN] at h
      rw [hm, h1, map_one]
      simpa using wittVector_27 (K := K)   (n := n) (x := F) hL 1 1
    · rw [coeff_eq_zero_of_natDegree_lt (hCoeffLeN ▸ hm), map_zero]; exact wittVector_12 _
  have hWittVector_3 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, OfEquivEquivCondition p K n F ((1 : ℕ) : ℝ) (wittVector_3 (x l))) →
        ∀ m, OfEquivEquivCondition p K n F ((1 : ℕ) : ℝ) (((derivative g).map wittVector_3).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : OfEquivEquivCondition p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using wittVector_27 (K := K) (n := n) (x := F) hL 0 (m + 1)
    simpa using lenInProof hL (hcoefImpl F hF (m + 1)) h1
  have hWittVectorEqNatDegreeMapLe : (g.map (wittVector_3 (N := N))).natDegree ≤ N := natDegree_map_le.trans hCoeffLeN.le
  have hDLeN : ((derivative g).map (wittVector_3 (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans
      ((natDegree_derivative_le g).trans (by rw [hCoeffLeN]; exact Nat.sub_le N 1))
  have hWittVector : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      OfEquivEquivCondition p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, OfEquivEquivCondition p K n F ((1 : ℕ) : ℝ) (wittVector_3 (x l))) →
          OfEquivEquivCondition p K n F ((N + 1) * 1 : ℕ)
            (((derivative g).map wittVector_3).eval (WittVector.teichmuller p e)) :=
    fun F heImpl hF => evalInProof_3 hL _ _ (hWittVector_3 F hF) heImpl hDLeN
  have hNatDegreeLeN : (((derivative g).map wittVector_3).eval (WittVector.teichmuller p e)).coeff 0 = d :=
    funext fun i => by
      rw [coeffEqProj, projEqEval]
      simp only [proj, WittVector.map_teichmuller, hd]
      exact evalIdentity_76 _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map wittVector_3).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, hNatDegreeLeN, WittVector.teichmuller_coeff_zero]
    funext i; exact (hMulIdentity_28 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => wittVector_3 (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have hWittVectorEqGen : OfEquivEquivCondition p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := castOne hL none
  have hGenIdentity_2 : ∀ l, OfEquivEquivCondition p K n F₁ ((1 : ℕ) : ℝ) (wittVector_3 (x l)) := fun l => castOne hL (some l)
  have hWittVectorEqGen_2 : OfEquivEquivCondition p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := castOne hL none
  have hWittVectorEqGen_3 : OfEquivEquivCondition p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) :=
    castOne hL (some none)
  have hWittVectorEqCastOne : ∀ l, OfEquivEquivCondition p K n F₂ ((1 : ℕ) : ℝ) (wittVector_3 (x l)) :=
    fun l => castOne hL (some (some l))
  have hv₁ : OfEquivEquivCondition p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := wittVectorTeichmuller_2 (lenInProof hL (hWittVector F₁ hWittVectorEqGen hGenIdentity_2) hWittVectorEqGen)
    rw [hΛ] at h
    exact gcongrInProof_2 hL h (by omega)
  set submonoidInProof_6 := ((derivative g).map wittVector_3).eval (WittVector.teichmuller p e) *
    WittVector.teichmuller p u₀ with polynomialInProof_118
  have hI : OfEquivEquivCondition p K n F₂ ((N + 2 : ℕ) : ℝ) submonoidInProof_6 :=
    gcongrInProof_2 hL (lenInProof hL (hWittVector F₂ hWittVectorEqGen_3 hWittVectorEqCastOne) hWittVectorEqGen_2) (by omega)
  have hI0 : submonoidInProof_6.coeff 0 = fun i => (e i)⁻¹ := by
    rw [polynomialInProof_118, WittVector.mul_coeff_zero, hNatDegreeLeN, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, minimalPeriodInProof]
    rw [hMulIdentity_28 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hd0Impl i), one_mul]
  set wittVectorCoeff_6 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with hMatrixIdentity_4
  have hε0 : wittVectorCoeff_6.coeff 0 = e := by rw [hMatrixIdentity_4, WittVector.coeff_mk, he]
  have hDerivativeIdentity_5 : (((derivative g).map wittVector_3).eval wittVectorCoeff_6).coeff 0 = d := funext fun i => by
    rw [coeffEqProj, projEqEval, hMatrixIdentity_4, projIdentity_9, hd]
  have hInfinitePlace : OfEquivEquivCondition p K n F₂ c₂ wittVectorCoeff_6 := by
    refine hc₂ p K _ _ F₂ (g.map wittVector_3) wittVectorCoeff_6 (e * u₀) hWittVectorEqNatDegreeMapLe
      (fun m => gcongrInProof_2 hL (hcoefImpl F₂ hWittVectorEqCastOne m) (by norm_num)) ?_ ?_ ?_ ?_
    · refine wIdentity_3 fun i => ?_
      rw [projEqEval, hMatrixIdentity_4, projIdentity_9, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, hDerivativeIdentity_5]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, minimalPeriodInProof]
      rw [hMulIdentity_28 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (hd0Impl i)]
    · rw [hε0]; exact gcongrInProof_2 hL hWittVectorEqGen_3 (by norm_num)
    · rw [map_mul]; exact gcongrInProof_2 hL (lenInProof hL hWittVectorEqGen_3 hWittVectorEqGen_2) (by norm_num)
  set subringZMod : ζ → WittVector p (Fin N → Ω) := fun w => WittVector.mk p fun j i => (Z i w).coeff j
    with hZModEqSubgroup
  have hZ0 : ∀ w, (∑ j : Fin (M + 1), wittVector_3 (x (a w j)) * submonoidInProof_6 ^ (j : ℕ)).coeff 0 = (subringZMod w).coeff 0 :=
    fun w => by
      funext i
      rw [wittVectorEqCoeff_8, hI0]
      simp only [hZModEqSubgroup, WittVector.coeff_mk, he]
      have hz := congrArg WittVector.constantCoeff (hZImpl i w)
      simp only [map_mul, map_pow, map_sum, wittVectorEqCoeff_9] at hz
      exact sumEqZ _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, OfEquivEquivCondition p K n F₂ c₄ (subringZMod w) := fun w => by
    have hA : OfEquivEquivCondition p K n F₂ (M * c₂ : ℕ) (wittVectorCoeff_6 ^ M) := wittVectorSucc hL hInfinitePlace M
    have hB : OfEquivEquivCondition p K n F₂ (1 + M * c₂ : ℕ)
        (-(∑ j : Fin (M + 1), wittVector_3 (x (a w j)) * wittVectorCoeff_6 ^ (M - j))) :=
      arithmeticFixedDegree_4 hL (sumMembership_4 hL _ _ fun j _ => gcongrInProof_2 hL
        (lenInProof hL (hWittVectorEqCastOne _) (wittVectorSucc hL hInfinitePlace (M - j)))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : OfEquivEquivCondition p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), wittVector_3 (x (a w j)) * submonoidInProof_6 ^ (j : ℕ)) :=
      sumMembership_4 hL _ _ fun j _ => gcongrInProof_2 hL (lenInProof hL (hWittVectorEqCastOne _) (wittVectorSucc hL hI j))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _)
    refine hc₄ p K _ _ F₂
      (C (wittVectorCoeff_6 ^ M) * X + C (-(∑ j : Fin (M + 1), wittVector_3 (x (a w j)) * wittVectorCoeff_6 ^ (M - j))))
      (subringZMod w) ((submonoidInProof_6 ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine arithmeticFixedDegree hL ?_ ?_
      · split_ifs
        · exact gcongrInProof_2 hL hA ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _))
        · exact wittVector_12 _
      · split_ifs
        · exact gcongrInProof_2 hL hB (Nat.le_add_right _ _)
        · exact wittVector_12 _
    · refine wIdentity_3 fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, hMatrixIdentity_4, hZModEqSubgroup, projIdentity_9,
        projEqA]
      rw [hZImpl i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [coeffIdentity_31, coeffIdentity_31, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← hZ0 w]
      exact gcongrInProof_2 hL (wittVectorTeichmuller_2 hΨ)
        (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
    · exact gcongrInProof_2 hL (wittVectorTeichmuller_2 (wittVectorSucc hL hI M)) (Nat.le_add_left _ _)
  have hSubringZModIdentity : ev K (fun _ : ζ => n) subringZMod R = fun _ => y := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ subringZMod R) = y
    rw [hy i]
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun _ => y : Fin N → Ω) ∈ submoduleInProof_17 p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := (hL p K n _ _ F₂).2.2.2.2.2.2.2 ζ subringZMod c₄ k hZc (Submodule.mem_map_of_mem aevalCoeff_5)
    rw [AlgHom.toLinearMap_apply, hSubringZModIdentity] at h
    exact (hL p K n _ _ F₂).1 (by push_cast; linarith) h
  have hclImpl := submoduleMemMap p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2) (c₄ * k + 1) hn hvu hv₁ _
    hmem
  have hCoeffIdentity_4 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, wittVectorEqCoeff_9]
  have hfin := submoduleMemMap_2 p K n N η Ω x e _ hn hCoeffIdentity_4 _ hclImpl
  have h1 : (∑ i, expBound ε i ^ (c₄ * k + 1)).coeff 0 = ∑ i, v i ^ (c₄ * k + 1) := by
    rw [← wittVectorEqCoeff_9, map_sum]; simp only [map_pow, wittVectorEqCoeff_9, hvImpl]
  have key : (∑ i, expBound ε i ^ (c₄ * k + 1)).coeff 0 ^ p ^ (n - 1) * y =
      ∑ i, (v ^ ((c₄ * k + 1) * p ^ (n - 1)) * fun _ => y : Fin N → Ω) i := by
    rw [h1, sum_pow_char_pow (p := p), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]
  rw [key]
  exact hfin

end Arithmetic.V.EffectiveForm.ModelProximityRelations

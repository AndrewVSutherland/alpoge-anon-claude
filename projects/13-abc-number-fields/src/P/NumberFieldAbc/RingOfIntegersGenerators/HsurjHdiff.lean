import P.NumberFieldAbc.RingOfIntegersGenerators.HouseDegree

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial

private def CondSuccCondition {R : Type} [CommRing R] (m : Ideal R) (d : ℕ) (x y : R) : Prop :=
  y ∈ m ^ d ∧ x - y ∈ m ^ (d + 1)

private theorem CondSuccCondition.mul {R : Type} [CommRing R] {m : Ideal R} {d e : ℕ} {x y x' y' : R}
    (h : CondSuccCondition m d x y) (h' : CondSuccCondition m e x' y') : CondSuccCondition m (d + e) (x * x') (y * y') := by
  refine ⟨by rw [pow_add]; exact Ideal.mul_mem_mul h.1 h'.1, ?_⟩
  have hx : x ∈ m ^ d := by
    have := Ideal.add_mem _ h.1 (Ideal.pow_le_pow_right (Nat.le_succ d) h.2)
    rwa [add_sub_cancel] at this
  have e1 : x * x' - y * y' = x * (x' - y') + (x - y) * y' := by ring
  rw [e1]
  refine Ideal.add_mem _ ?_ ?_
  · have := Ideal.mul_mem_mul hx h'.2
    rwa [← pow_add, show d + (e + 1) = d + e + 1 by omega] at this
  · have := Ideal.mul_mem_mul h.2 h'.1
    rwa [← pow_add, show d + 1 + e = d + e + 1 by omega] at this

private theorem CondSuccCondition.ackMembership {R : Type} [CommRing R] (m : Ideal R) : CondSuccCondition m 0 (1 : R) 1 :=
  ⟨by simp, by simp⟩

private theorem CondSuccCondition.pow {R : Type} [CommRing R] {m : Ideal R} {d : ℕ} {x y : R}
    (h : CondSuccCondition m d x y) (k : ℕ) : CondSuccCondition m (d * k) (x ^ k) (y ^ k) := by
  induction k with
  | zero => simpa using CondSuccCondition.ackMembership m
  | succ k ih => rw [Nat.mul_succ, pow_succ, pow_succ]; exact ih.mul h

private theorem CondSuccCondition.inlMemInr {R ι : Type} [CommRing R] {m : Ideal R} (u : Finset ι) (d : ι → ℕ)
    (x y : ι → R) (h : ∀ i ∈ u, CondSuccCondition m (d i) (x i) (y i)) :
    CondSuccCondition m (∑ i ∈ u, d i) (∏ i ∈ u, x i) (∏ i ∈ u, y i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using CondSuccCondition.ackMembership m
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a u)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem xEqFinsupp {r : ℕ} (x : Fin r →₀ ℕ) (hx : x.degree < 2) :
    x = 0 ∨ ∃ k, x = Finsupp.single k 1 := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  right
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 h0
  refine ⟨k, ?_⟩
  have hkx : x k ≤ x.degree := Finsupp.le_degree k x
  have hk1Impl : x k = 1 := by simp at hk; omega
  ext j
  by_cases hj : j = k
  · subst hj; simp [hk1Impl]
  · rw [Finsupp.single_apply, ite_eq_right_iff.2 (fun h => absurd h.symm hj)]
    by_contra hNeInProof
    have : x j + x k ≤ x.degree := by
      rw [Finsupp.degree_eq_sum]
      have := Finset.add_le_sum (f := fun i => x i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j) (Finset.mem_univ k) hj
      exact this
    omega

private theorem coeffIdentity_117 {r : ℕ} {R : Type} [CommRing R] (k : Fin r)
    (p q : MvPolynomial (Fin r) R) :
    (p * q).coeff (Finsupp.single k 1) =
      p.coeff 0 * q.coeff (Finsupp.single k 1) + p.coeff (Finsupp.single k 1) * q.coeff 0 := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

private theorem mvPolynomialIdentity_7 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (k : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) : k (aeval v P) = aeval (k ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

section Expansion
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F)

private def mvPolynomialInProof_461 : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
  (aeval fun i => C ((s i : 𝓞 F) : F) + X i : MvPolynomial (Fin r) ℤ →ₐ[ℤ] _).toRingHom

private def mvPolynomialInProof_480 : MvPolynomial (Fin r) ℤ →+* F :=
  (aeval fun i => ((s i : 𝓞 F) : F) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] F).toRingHom

private def mvPolynomialInProof_485 (g : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) F :=
  ∑ k, C ((mvPolynomialInProof_461 s g).coeff (Finsupp.single k 1)) * X k

omit [NumberField F] in
private theorem mvPolynomialEqAlgebraMap_14 (P : MvPolynomial (Fin r) ℤ) :
    mvPolynomialInProof_461 s P = map (algebraMap (𝓞 F) F) (mvPolynomialInProof_25 s P) := by
  rw [mvPolynomialInProof_25, mvPolynomialIdentity_7 (map (algebraMap (𝓞 F) F)) (fun i => C (s i) + X i) P]
  simp [mvPolynomialInProof_461, Function.comp_def]

omit [NumberField F] in
private theorem mvPolynomialIdentity_237 (P : MvPolynomial (Fin r) ℤ) :
    (mvPolynomialInProof_461 s P).coeff 0 = mvPolynomialInProof_480 s P := by
  rw [← constantCoeff_eq]
  simp only [mvPolynomialInProof_461, mvPolynomialInProof_480, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (constantCoeff : MvPolynomial (Fin r) F →+* F)
      (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) P)
    = _ from mvPolynomialIdentity_7 _ _ P]
  simp [Function.comp_def]

private theorem mvPolynomialIff_15 (P : MvPolynomial (Fin r) ℤ) :
    P ∈ evalEqZero_4 s ↔ mvPolynomialInProof_480 s P = 0 := by
  rw [evalEqZero_4, RingHom.mem_ker]
  simp only [mvPolynomialInProof_480, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (aeval fun i => ((s i : 𝓞 F) : F)) P = algebraMap (𝓞 F) F (aeval s P) from
    (mvPolynomialIdentity_7 (algebraMap (𝓞 F) F) s P).symm]
  exact ⟨fun h => by rw [h, map_zero], fun h => IsFractionRing.injective (𝓞 F) F (by simpa using h)⟩

omit [NumberField F] in
private theorem mvPolynomialMemIdealOfVars {a : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hP : DegreeCoeffCondition a (mvPolynomialInProof_25 s P) 0) : mvPolynomialInProof_461 s P ∈ idealOfVars (Fin r) F ^ a := by
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [mvPolynomialEqAlgebraMap_14, coeff_map, hP x hx]
  simp

private theorem mvPolynomialMemIdealOfVars_2 {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ evalEqZero_4 s ^ k) :
    mvPolynomialInProof_461 s P ∈ idealOfVars (Fin r) F ^ k := by
  have hle : Ideal.map (mvPolynomialInProof_461 s) (evalEqZero_4 s) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap]
    intro Q hQ
    rw [Ideal.mem_comap, ← pow_one (idealOfVars (Fin r) F), mem_pow_idealOfVars_iff']
    intro x hx
    have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
    rw [hx0, mvPolynomialIdentity_237, ← mvPolynomialIff_15]
    exact hQ
  have := Ideal.mem_map_of_mem (mvPolynomialInProof_461 s) hP
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono hle k this

private theorem idealOfVarsMvPolynomial {g : MvPolynomial (Fin r) ℤ} (hg : g ∈ evalEqZero_4 s) :
    CondSuccCondition (idealOfVars (Fin r) F) 1 (mvPolynomialInProof_461 s g) (mvPolynomialInProof_485 s g) := by
  classical
  constructor
  · rw [pow_one]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · rw [mem_pow_idealOfVars_iff']
    intro x hx
    rcases xEqFinsupp x hx with rfl | ⟨k, rfl⟩
    · rw [coeff_sub, mvPolynomialIdentity_237, (mvPolynomialIff_15 s g).1 hg]
      simp [mvPolynomialInProof_485, coeff_C_mul, coeff_X]
    · simp [mvPolynomialInProof_485, coeff_C_mul, coeff_X, Finsupp.single_left_inj]

omit [NumberField F] in
private theorem idealOfVarsMvPolynomial_2 (c : MvPolynomial (Fin r) ℤ) :
    CondSuccCondition (idealOfVars (Fin r) F) 0 (mvPolynomialInProof_461 s c) (C (mvPolynomialInProof_480 s c)) := by
  refine ⟨by simp, ?_⟩
  rw [zero_add, mem_pow_idealOfVars_iff']
  intro x hx
  have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
  rw [hx0, coeff_sub, mvPolynomialIdentity_237, coeff_zero_C, sub_self]

private theorem idealOfVarsIdentity {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ evalEqZero_4 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ evalEqZero_4 s)
    (htf : ∀ P ∈ evalEqZero_4 s, t * P ∈ Ideal.span (Set.range f)) :
    ∃ σ : MvPolynomial (Fin r) F →ₐ[F] MvPolynomial (Fin r) F,
      (∀ i, σ (X i) ∈ idealOfVars (Fin r) F) ∧ ∀ j, σ (mvPolynomialInProof_485 s (f j)) = X j := by
  classical
  set c : F := mvPolynomialInProof_480 s t * ((δ : 𝓞 F) : F) with submoduleInProof_696
  have hc : c ≠ 0 := mul_ne_zero (fun h => ht ((mvPolynomialIff_15 s t).2 h)) (by simpa using hδ)
  have mulLeAdd : ∀ i, ∃ g : Fin r → MvPolynomial (Fin r) ℤ, ∀ k,
      ∑ j, mvPolynomialInProof_480 s (g j) * (mvPolynomialInProof_461 s (f j)).coeff (Finsupp.single k 1) =
        if i = k then c else 0 := by
    intro i
    obtain ⟨P, hP⟩ := hdiff i
    have hcoeff : ∀ μ : Fin r →₀ ℕ, μ.degree < 2 →
        (mvPolynomialInProof_461 s P).coeff μ = (C ((δ : 𝓞 F) : F) * X i : MvPolynomial (Fin r) F).coeff μ := by
      intro μ hμ
      rw [mvPolynomialEqAlgebraMap_14, coeff_map, hP μ hμ, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
      split_ifs <;> simp
    have qParamInProof_5 : P ∈ evalEqZero_4 s := by
      rw [mvPolynomialIff_15, ← mvPolynomialIdentity_237, hcoeff 0 (by simp)]
      simp [coeff_C_mul, coeff_X]
    obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (htf P qParamInProof_5)
    refine ⟨g, fun k => ?_⟩
    have h1 := congrArg (fun Q => (mvPolynomialInProof_461 s Q).coeff (Finsupp.single k 1)) hg
    simp only [map_sum, map_mul, coeff_sum, coeffIdentity_117, mvPolynomialIdentity_237,
      (mvPolynomialIff_15 s _).1 (hf _), (mvPolynomialIff_15 s P).1 qParamInProof_5, mul_zero, add_zero] at h1
    rw [h1, hcoeff _ (by simp), coeff_C_mul, coeff_X]
    by_cases hik : i = k
    · subst hik; simp [submoduleInProof_696, mul_comm]
    · have hNeInProof : Finsupp.single i 1 ≠ Finsupp.single k 1 :=
        fun h => hik (Finsupp.single_left_inj one_ne_zero |>.1 h)
      simp [hik, hNeInProof]
  choose g hg using mulLeAdd
  let B : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun j k => (mvPolynomialInProof_461 s (f j)).coeff (Finsupp.single k 1)
  let H : Matrix (Fin r) (Fin r) F := Matrix.of fun i j => c⁻¹ * mvPolynomialInProof_480 s (g i j)
  have independentInProof_2 : H * B = 1 := by
    ext i k
    simp only [Matrix.mul_apply, H, B, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hg,
      Matrix.one_apply]
    split_ifs <;> simp [hc]
  have hCoeffBound : B * H = 1 := mul_eq_one_comm.1 independentInProof_2
  refine ⟨aeval fun i => ∑ k, C (H i k) * X k, fun i => ?_, fun j => ?_⟩
  · rw [aeval_X]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · have hSumIdentity_32 : ∀ k, ∑ i, B j i * H i k = if j = k then 1 else 0 := fun k => by
      have := congrFun (congrFun hCoeffBound j) k
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [mvPolynomialInProof_485, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    calc ∑ i, C (B j i) * ∑ k, C (H i k) * X k = ∑ k, C (∑ i, B j i * H i k) * X k := by
          simp only [Finset.mul_sum, map_sum, Finset.sum_mul, map_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = X j := by simp [hSumIdentity_32]

private theorem aevalMemPow_2 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ evalEqZero_4 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ evalEqZero_4 s)
    (htf : ∀ P ∈ evalEqZero_4 s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    (W : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ)) (hW : ∀ d, W.coeff d ≠ 0 → d.degree = n)
    (hWt : mvPolynomialInProof_461 s (aeval f W) ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    aeval f W ∈ evalEqZero_4 s ^ (n + 1) := by
  classical
  obtain ⟨σ, locInProof_67, hMatrixZModEqAdd⟩ := idealOfVarsIdentity s hδ hdiff hf ht htf
  set V : MvPolynomial (Fin r) F := map (mvPolynomialInProof_480 s) W with aevalAppend
  have valuationAlgebraMap_5 : mvPolynomialInProof_461 s (aeval f W) - aeval (mvPolynomialInProof_485 s ∘ f) V ∈
      idealOfVars (Fin r) F ^ (n + 1) := by
    have e1 : mvPolynomialInProof_461 s (aeval f W) =
        ∑ d ∈ W.support, mvPolynomialInProof_461 s (W.coeff d) * ∏ i, mvPolynomialInProof_461 s (f i) ^ d i := by
      rw [aeval_def, eval₂_comp_left, eval₂_eq']
      simp
    have e2 : aeval (mvPolynomialInProof_485 s ∘ f) V =
        ∑ d ∈ W.support, C (mvPolynomialInProof_480 s (W.coeff d)) * ∏ i, mvPolynomialInProof_485 s (f i) ^ d i := by
      rw [aevalAppend, aeval_def, eval₂_map, eval₂_eq']
      simp
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun d hd => ?_
    have hdegImpl := hW d (mem_support_iff.1 hd)
    have h := (idealOfVarsMvPolynomial_2 s (W.coeff d)).mul (CondSuccCondition.inlMemInr Finset.univ d
      (fun i => mvPolynomialInProof_461 s (f i) ^ d i) (fun i => mvPolynomialInProof_485 s (f i) ^ d i)
      fun i _ => by simpa using (idealOfVarsMvPolynomial s (hf i)).pow (d i))
    rw [zero_add, ← Finsupp.degree_eq_sum, hdegImpl] at h
    exact h.2
  have hV : aeval (mvPolynomialInProof_485 s ∘ f) V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.sub_mem _ hWt valuationAlgebraMap_5
    rwa [sub_sub_cancel] at this
  have hTIdentity : σ (aeval (mvPolynomialInProof_485 s ∘ f) V) = V := by
    rw [← AlgHom.comp_apply, comp_aeval]
    simp only [Function.comp_apply, hMatrixZModEqAdd]
    exact aeval_X_left_apply V
  have hPowEqOne_2 : Ideal.map σ (idealOfVars (Fin r) F) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact locInProof_67 i
  have hMonotoneEqMono : V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.mem_map_of_mem σ hV
    rw [Ideal.map_pow, hTIdentity] at this
    exact Ideal.pow_right_mono hPowEqOne_2 _ this
  have hcoeff : ∀ d, W.coeff d ∈ evalEqZero_4 s := by
    intro d
    by_cases h0 : W.coeff d = 0
    · rw [h0]; exact Ideal.zero_mem _
    rw [mvPolynomialIff_15]
    have := (mem_pow_idealOfVars_iff' _ _).1 hMonotoneEqMono d (by rw [hW d h0]; omega)
    rwa [aevalAppend, coeff_map] at this
  rw [aeval_def, eval₂_eq']
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [pow_succ', Algebra.algebraMap_self, RingHom.id_apply]
  refine Ideal.mul_mem_mul (hcoeff d) ?_
  rw [← hW d (mem_support_iff.1 hd), Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hf i) _

private theorem powMembership_29 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, DegreeCoeffCondition 2 (mvPolynomialInProof_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ evalEqZero_4 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ evalEqZero_4 s)
    (htf : ∀ P ∈ evalEqZero_4 s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ evalEqZero_4 s ^ n)
    (hEvalGtElim : mvPolynomialInProof_461 s P ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    t ^ n * P ∈ evalEqZero_4 s ^ (n + 1) := by
  classical
  let ψ : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ) →ₐ[MvPolynomial (Fin r) ℤ]
    MvPolynomial (Fin r) ℤ := aeval f
  have hK : Ideal.map ψ (idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ)) =
      Ideal.span (Set.range f) := by
    rw [idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp [ψ]
  have hKI : Ideal.span (Set.range f) ≤ evalEqZero_4 s := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hf i
  have subIff_4 : t ^ n * P ∈ Ideal.span (Set.range f) ^ n := by
    have h1 : Ideal.span {t} * evalEqZero_4 s ≤ Ideal.span (Set.range f) :=
      Ideal.span_singleton_mul_le_iff.2 htf
    have h2 : t ^ n * P ∈ Ideal.span {t} ^ n * evalEqZero_4 s ^ n :=
      Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n) hP
    rw [← mul_pow] at h2
    exact Ideal.pow_right_mono h1 n h2
  rw [← hK, ← Ideal.map_pow] at subIff_4
  have hsurj : Function.Surjective ψ := fun a => ⟨C a, by simp [ψ]⟩
  obtain ⟨W, hW, hWP⟩ := (Ideal.mem_map_iff_of_surjective ψ hsurj).1 subIff_4
  set W' := homogeneousComponent n W with homogeneousComponentInProof
  have hrestImpl : W - W' ∈ idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ) ^ (n + 1) := by
    rw [mem_pow_idealOfVars_iff']
    intro x hx
    rw [coeff_sub, homogeneousComponentInProof, coeff_homogeneousComponent]
    split_ifs with h
    · exact sub_self _
    · rw [(mem_pow_idealOfVars_iff' _ _).1 hW x (by omega), sub_zero]
  have hPowEqBy_315 : ψ (W - W') ∈ evalEqZero_4 s ^ (n + 1) := by
    have := Ideal.mem_map_of_mem ψ hrestImpl
    rw [Ideal.map_pow, hK] at this
    exact Ideal.pow_right_mono hKI _ this
  have hNatDegreeEqPolynomial_2 : ∀ d, W'.coeff d ≠ 0 → d.degree = n := by
    intro d hd
    rw [homogeneousComponentInProof, coeff_homogeneousComponent] at hd
    by_contra h
    exact hd (by simp [h])
  have hsplit : ψ W = ψ W' + ψ (W - W') := by rw [← map_add, add_sub_cancel]
  have hDifferentiableAtIdentity_6 : mvPolynomialInProof_461 s (ψ W') ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have e : ψ W' = t ^ n * P - ψ (W - W') := by rw [← hWP, hsplit, add_sub_cancel_right]
    rw [e, map_sub, map_mul]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hEvalGtElim) (mvPolynomialMemIdealOfVars_2 s hPowEqBy_315)
  rw [← hWP, hsplit]
  exact Ideal.add_mem _ (aevalMemPow_2 s hδ hdiff hf ht htf n W' hNatDegreeEqPolynomial_2 hDifferentiableAtIdentity_6) hPowEqBy_315

end Expansion

theorem hsurjHdiff : ArithmeticAllDegreesFormCondition_27 := by
  intro monicInProof_37 F _ _ r a s δ hδ hsurj hdiff P hP
  induction a generalizing P with
  | zero => simp
  | succ n ih =>
    have hSumMemRange : P ∈ evalEqZero_4 s ^ n := ih P fun μ hμ => hP μ (by omega)
    have hEvalGtElim := mvPolynomialMemIdealOfVars s hP
    by_contra hnot
    have hJImpl : (evalEqZero_4 s ^ (n + 1)).colon {P} ≠ ⊤ := by
      intro h
      have h1 : (1 : MvPolynomial (Fin r) ℤ) ∈ (evalEqZero_4 s ^ (n + 1)).colon {P} :=
        h ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, one_smul] at h1
      exact hnot h1
    obtain ⟨M, hM, argumentInProof_8⟩ := Ideal.exists_le_maximal _ hJImpl
    by_cases hIM : evalEqZero_4 s ≤ M
    · obtain ⟨f, hf, t, htMImpl, htf⟩ := monicInProof_37 F r s M hsurj hM hIM
      have hmem := powMembership_29 s hδ hdiff hf (fun h => htMImpl (hIM h)) htf n hSumMemRange hEvalGtElim
      have : t ^ n ∈ M := argumentInProof_8 (Submodule.mem_colon_singleton.2 (by rwa [smul_eq_mul]))
      exact htMImpl (hM.isPrime.mem_of_pow_mem n this)
    · obtain ⟨u, hu, huM⟩ := Set.not_subset.1 hIM
      have : u ^ (n + 1) ∈ (evalEqZero_4 s ^ (n + 1)).colon {P} :=
        Submodule.mem_colon_singleton.2
          (by rw [smul_eq_mul]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu _))
      exact huM (hM.isPrime.mem_of_pow_mem _ (argumentInProof_8 this))

end Arithmetic.AllDegreesForm

module
public import P.FaltingsHeightBounds.HeightBaseChange.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.ThetaUniformization.LevelMap
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ENNRealLeSum
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.LamBoundAlgebraMap

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace AbelianVariety

variable {F : Type} [Field F] (A : AbelianVariety F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.points σ)

private lemma sectionValueIdentity {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U U' : Y.Opens} (hle : U' ≤ U) (s : Γ(Y, U)) (h : ⊤ ≤ P ⁻¹ᵁ U') :
    sectionValue P U' (Y.presheaf.map (homOfLE hle).op s) = sectionValue P U s := by
  have h' : ⊤ ≤ P ⁻¹ᵁ U := h.trans fun x hx => hle hx
  unfold sectionValue
  simp only [h, h', ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma sectionValueIdentity_6 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens) (s s' : Γ(Y, U)) :
    sectionValue P U (s * s') = sectionValue P U s * sectionValue P U s' := by
  unfold sectionValue
  split_ifs <;> simp

private lemma sectionValueIdentity_8 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens) (s s' : Γ(Y, U)) :
    sectionValue P U (s + s') = sectionValue P U s + sectionValue P U s' := by
  unfold sectionValue
  split_ifs <;> simp

private lemma sectionValueEqZero_2 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens) : sectionValue P U 0 = 0 := by
  unfold sectionValue
  split_ifs <;> simp

private lemma toOverOpens (U U' : A.toOver.left.Opens) [hU : Nonempty U] [hU' : Nonempty U'] :
    Nonempty (U ⊓ U' : A.toOver.left.Opens) := by
  obtain ⟨x, -, hx, hx'⟩ := (PreirreducibleSpace.isPreirreducible_univ (X := A.toOver.left))
    U U' U.isOpen U'.isOpen ⟨hU.some.1, trivial, hU.some.2⟩ ⟨hU'.some.1, trivial, hU'.some.2⟩
  exact ⟨⟨x, hx, hx'⟩⟩

private lemma mulGt_79 {f f' : A.functionField} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.ToOverOpensCondition ψ f h V) (hf' : A.ToOverOpensCondition ψ f' h' V) :
    A.ToOverOpensCondition ψ (f * f') (fun z => h z * h' z) V := by
  obtain ⟨U, hU, s, hs, hvImpl⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  have := A.toOverOpens U U'
  refine ⟨U ⊓ U', this, A.toOver.left.presheaf.map (homOfLE inf_le_left).op s *
    A.toOver.left.presheaf.map (homOfLE inf_le_right).op s', ?_, fun z hz => ?_⟩
  · rw [map_mul, ← hs, ← hs']
    simp only [Scheme.germToFunctionField]
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  · have hle : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(hvImpl z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨hle, ?_⟩
    show h z * h' z = _
    rw [sectionValueIdentity_6, sectionValueIdentity _ _ _ hle, sectionValueIdentity _ _ _ hle, (hvImpl z hz).2,
      (hv' z hz).2]

private lemma addGt_141 {f f' : A.functionField} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.ToOverOpensCondition ψ f h V) (hf' : A.ToOverOpensCondition ψ f' h' V) :
    A.ToOverOpensCondition ψ (f + f') (fun z => h z + h' z) V := by
  obtain ⟨U, hU, s, hs, hvImpl⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  have := A.toOverOpens U U'
  refine ⟨U ⊓ U', this, A.toOver.left.presheaf.map (homOfLE inf_le_left).op s +
    A.toOver.left.presheaf.map (homOfLE inf_le_right).op s', ?_, fun z hz => ?_⟩
  · rw [map_add, ← hs, ← hs']
    simp only [Scheme.germToFunctionField]
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  · have hle : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(hvImpl z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨hle, ?_⟩
    show h z + h' z = _
    rw [sectionValueIdentity_8, sectionValueIdentity _ _ _ hle, sectionValueIdentity _ _ _ hle, (hvImpl z hz).2,
      (hv' z hz).2]

private lemma sectionValueIdentity_14 (P : Spec (.of ℂ) ⟶ A.toOver.left)
    (hP : P ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom σ)) (a : F) :
    sectionValue P ⊤ (A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a)) = σ a := by
  have ht : ⊤ ≤ P ⁻¹ᵁ ⊤ := by simp
  unfold sectionValue
  simp only [ht, ↓reduceDIte]
  have e : P.appLE ⊤ ⊤ ht = P.appTop := P.appLE_eq_app
  have key : (Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫ P.appTop ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom = CommRingCat.ofHom σ := by
    rw [← Category.assoc A.toOver.hom.appTop, ← Scheme.Hom.comp_appTop, hP,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rw [e]
  have := congrArg (fun φ => φ.hom a) key
  simpa using this

private lemma algebraMapGt_5 (a : F) (V : Set (Fin n → ℂ)) :
    A.ToOverOpensCondition ψ (algebraMap F A.functionField a) (fun _ => σ a) V := by
  refine ⟨⊤, inferInstance, A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a), rfl,
    fun z _ => ⟨le_top, ?_⟩⟩
  exact (A.sectionValueIdentity_14 _ (Over.w (Additive.toMul (ψ z))) a).symm

private lemma ToOverOpensCondition.aEqZero {h : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.ToOverOpensCondition ψ 0 h V) : ∀ z ∈ V, h z = 0 := by
  obtain ⟨U, hU, s, hs, hvImpl⟩ := hf
  have hs0 : s = 0 := A.toOver.left.germToFunctionField_injective U (by rw [hs, map_zero])
  intro z hz
  rw [(hvImpl z hz).2, hs0, sectionValueEqZero_2]

end AbelianVariety

section Combination

variable {F : Type} [Field F] (A : AbelianVariety F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.points σ) {L : Type} [Field L] [Algebra F L] (i : L →+* ℂ) {d : ℕ}
  (b : Module.Basis (Fin d) F L) (V : Set (Fin n → ℂ))

private def FunctionFieldCondition_8 (φ : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ (f : Fin d → A.functionField) (h : Fin d → (Fin n → ℂ) → ℂ),
    (∀ l, A.ToOverOpensCondition ψ (f l) (h l) V) ∧ ∀ z ∈ V, φ z = ∑ l, i (b l) * h l z

variable {A ψ i b V}

private lemma FunctionFieldCondition_8.congr {φ φ' : (Fin n → ℂ) → ℂ}
    (hφ : FunctionFieldCondition_8 A ψ i b V φ) (he : ∀ z ∈ V, φ z = φ' z) :
    FunctionFieldCondition_8 A ψ i b V φ' := by
  obtain ⟨f, h, hf, hφ⟩ := hφ
  exact ⟨f, h, hf, fun z hz => (he z hz).symm.trans (hφ z hz)⟩

private lemma mulGt_120 (hσ : i.comp (algebraMap F L) = σ) {f : A.functionField}
    {h : (Fin n → ℂ) → ℂ} (hf : A.ToOverOpensCondition ψ f h V) (a : L) :
    FunctionFieldCondition_8 A ψ i b V fun z => i a * h z := by
  refine ⟨fun l => algebraMap F _ (b.repr a l) * f, fun l z => σ (b.repr a l) * h z,
    fun l => A.mulGt_79 ψ (A.algebraMapGt_5 ψ _ V) hf, fun z _ => ?_⟩
  dsimp only
  conv_lhs => rw [← b.sum_repr a]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def, map_mul, ← hσ, RingHom.comp_apply]
  ring

private lemma FunctionFieldCondition_8.add {φ φ' : (Fin n → ℂ) → ℂ}
    (hφ : FunctionFieldCondition_8 A ψ i b V φ) (hφ' : FunctionFieldCondition_8 A ψ i b V φ') :
    FunctionFieldCondition_8 A ψ i b V fun z => φ z + φ' z := by
  obtain ⟨f, h, hf, he⟩ := hφ
  obtain ⟨f', h', hf', heImpl⟩ := hφ'
  refine ⟨fun l => f l + f' l, fun l z => h l z + h' l z,
    fun l => A.addGt_141 ψ (hf l) (hf' l), fun z hz => ?_⟩
  dsimp only
  rw [he z hz, heImpl z hz, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

private lemma zeroGt_10 : FunctionFieldCondition_8 A ψ i b V fun _ => 0 := by
  have h0 := A.algebraMapGt_5 ψ (0 : F) V
  rw [map_zero, map_zero] at h0
  exact ⟨fun _ => 0, fun _ _ => 0, fun _ => h0, fun z _ => by simp⟩

private lemma sumGt_76 {ι : Type} (s : Finset ι) {φ : ι → (Fin n → ℂ) → ℂ}
    (hφ : ∀ k ∈ s, FunctionFieldCondition_8 A ψ i b V (φ k)) :
    FunctionFieldCondition_8 A ψ i b V fun z => ∑ k ∈ s, φ k z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zeroGt_10
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hφ k (Finset.mem_insert_of_mem hk))

private lemma FunctionFieldCondition_8.mul (hσ : i.comp (algebraMap F L) = σ)
    {φ φ' : (Fin n → ℂ) → ℂ} (hφ : FunctionFieldCondition_8 A ψ i b V φ)
    (hφ' : FunctionFieldCondition_8 A ψ i b V φ') :
    FunctionFieldCondition_8 A ψ i b V fun z => φ z * φ' z := by
  obtain ⟨f, h, hf, he⟩ := hφ
  obtain ⟨f', h', hf', heImpl⟩ := hφ'
  have hs : FunctionFieldCondition_8 A ψ i b V
      fun z => ∑ l, ∑ l', i (b l * b l') * (h l z * h' l' z) :=
    sumGt_76 _ fun l _ => sumGt_76 _ fun l' _ =>
      mulGt_120 hσ (A.mulGt_79 ψ (hf l) (hf' l')) _
  refine hs.congr fun z hz => ?_
  rw [he z hz, heImpl z hz, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by rw [map_mul]; ring

private lemma mulGt_99 (hσ : i.comp (algebraMap F L) = σ)
    {f : A.functionField} {h : (Fin n → ℂ) → ℂ} (hf : A.ToOverOpensCondition ψ f h V) :
    FunctionFieldCondition_8 A ψ i b V h :=
  (mulGt_120 hσ hf 1).congr fun z _ => by simp

private lemma mapOneMulGtGt (hσ : i.comp (algebraMap F L) = σ) (a : L) :
    FunctionFieldCondition_8 A ψ i b V fun _ => i a := by
  have h1 := A.algebraMapGt_5 ψ (1 : F) V
  rw [map_one, map_one] at h1
  exact (mulGt_120 hσ h1 a).congr fun z _ => by simp

private lemma evalGt_29 (hσ : i.comp (algebraMap F L) = σ) {ι : Type}
    {r : ι → (Fin n → ℂ) → ℂ} (hr : ∀ c, FunctionFieldCondition_8 A ψ i b V (r c))
    (Q : MvPolynomial ι L) :
    FunctionFieldCondition_8 A ψ i b V fun z => eval₂ i (fun c => r c z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using mapOneMulGtGt hσ a
  | add p q hp hq => simpa [eval₂_add] using hp.add hq
  | mul_X p c hp => simpa [eval₂_mul] using hp.mul hσ (hr c)

end Combination

section Theta

variable {g M : ℕ}

private lemma evalIdentity_275 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => expInProof_2 M τ z c) P z =
      eval₂ i (fun c => expInProof_2 M τ z c) P := by
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => expInProof_2 M τ z c) P
  exact h

private lemma mvPolynomialIff_5 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    P ∈ idealMvPolynomial_3 L i τ M ↔ ∀ z, eval₂ i (fun c => expInProof_2 M τ z c) P = 0 := by
  rw [idealMvPolynomial_3, RingHom.mem_ker, funext_iff]
  simp only [evalIdentity_275, Pi.zero_apply]

private lemma evalGt_5 {ι L : Type} [Field L] (i : L →+* ℂ) {r : ι → ℂ → ℂ}
    (hr : ∀ c, Differentiable ℂ (r c)) (Q : MvPolynomial ι L) :
    Differentiable ℂ fun t => eval₂ i (fun c => r c t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact differentiable_const (i a)
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p c hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hr c)

private lemma evalEqZero_114 (hLogBound_36 : MatrixSiegelCondition_22) {L : Type} [Field L]
    (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (Q : MvPolynomial (CharZeroDerivationRankGermData g M) L) {V : Set (Fin g → ℂ)} (hV : IsOpen V) {z₀ : Fin g → ℂ}
    (hz₀ : z₀ ∈ V) (h0 : ∀ z ∈ V, eval₂ i (fun c => expInProof_2 M τ z c) Q = 0)
    (w : Fin g → ℂ) : eval₂ i (fun c => expInProof_2 M τ w c) Q = 0 := by
  set φ : ℂ → ℂ := fun t => eval₂ i (fun c => expInProof_2 M τ (z₀ + t • (w - z₀)) c) Q
  have hφ : Differentiable ℂ φ :=
    evalGt_5 i (fun c => hLogBound_36 g M τ hτ c z₀ (w - z₀)) Q
  have hFilterEqBy_14 : Filter.Tendsto (fun t : ℂ => z₀ + t • (w - z₀)) (nhds 0) (nhds z₀) := by
    have hc : Continuous fun t : ℂ => z₀ + t • (w - z₀) := by fun_prop
    simpa using hc.tendsto 0
  have logHeightLeFinrank : φ =ᶠ[nhds 0] 0 :=
    (hFilterEqBy_14.eventually (hV.mem_nhds hz₀)).mono fun t ht => h0 _ ht
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hφ.analyticAt t
  have hon := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) logHeightLeFinrank (Set.mem_univ 1)
  simpa [φ] using hon

private lemma mvPolynomialIdentity_27 {ι L : Type} [Field L] (i : L →+* ℂ)
    {Q : MvPolynomial ι L} {e : ℕ} (hQ : Q.IsHomogeneous e) (a : ℂ) (x : ι → ℂ) :
    eval₂ i (fun c => a * x c) Q = a ^ e * eval₂ i x Q := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdegImpl : ∑ c ∈ m.support, m c = e := by
    have := hQ (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [Finset.prod_congr rfl fun c _ => mul_pow a (x c) (m c), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private lemma oneIdentity_450 (hg : g = 0) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : CharZeroDerivationRankGermData g M) : expInProof_2 M τ z c = 1 := by
  subst hg
  simp [expInProof_2, dotProduct, tsum_fintype]

end Theta

private lemma coeffNeAlgebraMap {ι L : Type} [Field L] (i : L →+* ℂ) (P : MvPolynomial ι ℂ) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (Q : Fin m → MvPolynomial ι L),
      (letI := i.toAlgebra; LinearIndependent L c) ∧
      (∀ k α, (Q k).coeff α ≠ 0 → P.coeff α ≠ 0) ∧ P = ∑ k, C (c k) * map i (Q k) := by
  classical
  let _ := i.toAlgebra
  set W : Submodule L ℂ := Submodule.span L ((fun α => P.coeff α) '' (↑P.support : Set (ι →₀ ℕ)))
  have : FiniteDimensional L W :=
    FiniteDimensional.span_of_finite L (P.support.finite_toSet.image _)
  have hmem : ∀ α, P.coeff α ∈ W := by
    intro α
    by_cases h : P.coeff α = 0
    · rw [h]; exact W.zero_mem
    · exact Submodule.subset_span ⟨α, by simpa [mem_support_iff] using h, rfl⟩
  set c := Module.finBasis L W
  set κ : (ι →₀ ℕ) → Fin (Module.finrank L W) → L := fun α => c.repr ⟨P.coeff α, hmem α⟩
  have hκ : ∀ α k, κ α k ≠ 0 → P.coeff α ≠ 0 := by
    intro α k h hc
    apply h
    have h0 : (⟨P.coeff α, hmem α⟩ : W) = 0 := Subtype.ext hc
    simp [κ, h0]
  set Q : Fin (Module.finrank L W) → MvPolynomial ι L :=
    fun k => ∑ α ∈ P.support, monomial α (κ α k)
  have hQ : ∀ k β, (Q k).coeff β = κ β k := by
    intro k β
    simp only [Q, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with h
    · rfl
    · by_contra h'
      exact h (hκ β k (Ne.symm h'))
  refine ⟨Module.finrank L W, fun k => c k, Q, ?_, ?_, ?_⟩
  · exact c.linearIndependent.map' W.subtype W.ker_subtype
  · intro k α h
    rw [hQ] at h
    exact hκ α k h
  · ext α
    rw [coeff_sum]
    simp only [coeff_C_mul, coeff_map]
    have hs := congrArg Subtype.val (c.sum_repr ⟨P.coeff α, hmem α⟩)
    rw [Submodule.coe_sum] at hs
    refine hs.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Submodule.coe_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm, hQ]

private lemma toAlgebraLinearIndependent_3 {F L : Type} [Field F] [Field L] [Algebra F L]
    (i : L →+* ℂ) {σ : F →+* ℂ} (hσ : i.comp (algebraMap F L) = σ) {d m : ℕ}
    (b : Module.Basis (Fin d) F L) {c : Fin m → ℂ}
    (hc : letI := i.toAlgebra; LinearIndependent L c) :
    letI := σ.toAlgebra; LinearIndependent F fun p : Fin d × Fin m => i (b p.1) * c p.2 := by
  let _ := i.toAlgebra
  let _ := σ.toAlgebra
  have : IsScalarTower F L ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    simp only [RingHom.algebraMap_toAlgebra, ← hσ, RingHom.comp_apply]
  have h := linearIndependent_smul b.linearIndependent hc
  simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h

private lemma AbelianVariety.ToOverOpensCondition.mono {F : Type} [Field F] {A : AbelianVariety F}
    {σ : F →+* ℂ} {n : ℕ} {ψ : (Fin n → ℂ) → A.points σ} {f : A.functionField}
    {h : (Fin n → ℂ) → ℂ} {V W : Set (Fin n → ℂ)} (hf : A.ToOverOpensCondition ψ f h V) (hW : W ⊆ V) :
    A.ToOverOpensCondition ψ f h W := by
  obtain ⟨U, hU, s, hs, hvImpl⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => hvImpl z (hW hz)⟩

private lemma existsIsOpen {ι E : Type} [TopologicalSpace E] [Finite ι]
    (D : ι → Set E → Prop) (hmono : ∀ c V W, W ⊆ V → D c V → D c W)
    (hex : ∀ c V₀, IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ D c V)
    {V₀ : Set E} (locInl : IsOpen V₀) (hNeInProof : V₀.Nonempty) :
    ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ ∀ c, D c V := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ ∀ c ∈ s, D c V by
    obtain ⟨V, h1, h2, h3, h4⟩ := h Finset.univ
    exact ⟨V, h1, h2, h3, fun c => h4 c (Finset.mem_univ c)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨V₀, subset_rfl, locInl, hNeInProof, by simp⟩
  | insert a s ha ih =>
    obtain ⟨V, hV, hVo, hVneImpl, hD⟩ := ih
    obtain ⟨W, hW, isOpenInProof_31, hWne, hDa⟩ := hex a V hVo hVneImpl
    refine ⟨W, hW.trans hV, isOpenInProof_31, hWne, fun c hc => ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hDa
    · exact hmono c V W hW (hD c hc)

private lemma toAlgebraLinearIndependent_2 {F : Type} [Field F] {A : AbelianVariety F} {σ : F →+* ℂ}
    {ψ : (Fin A.dim → ℂ) → A.points σ} {L : Type} [Field L] [Algebra F L] {i : L →+* ℂ}
    (hσ : i.comp (algebraMap F L) = σ) {d : ℕ} {b : Module.Basis (Fin d) F L} {M : ℕ}
    (hM : 0 < M) {Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ} (mvPowerSeriesPderiv : SiegelImpl Ω)
    (hLogBound_36 : MatrixSiegelCondition_22)
    (hdisj : ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.functionField)
      (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) → (∀ k, A.ToOverOpensCondition ψ (f k) (h k) V) →
      (∀ z ∈ V, ∑ k, c k * h k z = 0) → ∀ k, f k = 0)
    {V : Set (Fin A.dim → ℂ)} (hVo : IsOpen V) (hVneImpl : V.Nonempty)
    (hr : ∀ c, FunctionFieldCondition_8 A ψ i b V fun z => expInProof_59 hM Ω c z)
    {P : MvPolynomial (CharZeroDerivationRankGermData A.dim M) ℂ} (hP : P ∈ idealMvPolynomial_3 ℂ (RingHom.id ℂ) Ω M)
    (w : (Fin A.dim → ℂ) → ℂ) (hw : ∀ z ∈ V, w z ≠ 0)
    (evalEqNatDegree : ∀ Q : MvPolynomial (CharZeroDerivationRankGermData A.dim M) L, (∀ α, Q.coeff α ≠ 0 → P.coeff α ≠ 0) →
      ∀ z ∈ V, eval₂ i (fun c => expInProof_2 M Ω z c) Q =
        w z * eval₂ i (fun c => expInProof_59 hM Ω c z) Q) :
    P ∈ Ideal.map (MvPolynomial.map i) (idealMvPolynomial_3 L i Ω M) := by
  obtain ⟨m, c, Q, hc, hsupp, hPeq⟩ := coeffNeAlgebraMap i P
  have hCombIdentity : ∀ k, FunctionFieldCondition_8 A ψ i b V
      fun z => eval₂ i (fun c => expInProof_59 hM Ω c z) (Q k) :=
    fun k => evalGt_29 hσ hr (Q k)
  choose G H hGH hHe using hCombIdentity
  have hHe : ∀ k, ∀ z ∈ V, eval₂ i (fun c => expInProof_59 hM Ω c z) (Q k) =
      ∑ l, i (b l) * H k l z := hHe
  have hrel : ∀ z, ∑ k, c k * eval₂ i (fun c => expInProof_2 M Ω z c) (Q k) = 0 := by
    intro z
    have h := (mvPolynomialIff_5 _ _ _).1 hP z
    rw [hPeq] at h
    simpa [eval₂_sum, eval₂_mul, eval₂_C, eval₂_map] using h
  have hsum : ∀ z ∈ V, ∑ p : Fin d × Fin m, i (b p.1) * c p.2 * H p.2 p.1 z = 0 := by
    intro z hz
    have h1 : ∑ k, c k * (w z * ∑ l, i (b l) * H k l z) = 0 := by
      rw [← hrel z]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [evalEqNatDegree (Q k) (hsupp k) z hz, hHe k z hz]
    have h2 : w z * ∑ k, c k * ∑ l, i (b l) * H k l z = 0 := by
      rw [Finset.mul_sum, ← h1]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h3 := (mul_eq_zero.mp h2).resolve_left (hw z hz)
    rw [← h3, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hzeroImpl : ∀ k l, G k l = 0 := by
    intro k l
    let _ := σ.toAlgebra
    have hlinImpl := (toAlgebraLinearIndependent_3 i hσ b hc).comp _ finProdFinEquiv.symm.injective
    have := hdisj (d * m) (fun j => i (b (finProdFinEquiv.symm j).1) * c (finProdFinEquiv.symm j).2)
      (fun j => G (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1)
      (fun j => H (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1) V hVo hVneImpl hlinImpl
      (fun j => hGH _ _)
      (fun z hz => (finProdFinEquiv.symm.sum_comp
        (fun p => i (b p.1) * c p.2 * H p.2 p.1 z)).trans (hsum z hz))
      (finProdFinEquiv (l, k))
    simpa using this
  have hvan : ∀ k, ∀ z ∈ V, eval₂ i (fun c => expInProof_2 M Ω z c) (Q k) = 0 := by
    intro k z hz
    rw [evalEqNatDegree (Q k) (hsupp k) z hz, hHe k z hz]
    have hH : ∀ l, H k l z = 0 := fun l =>
      AbelianVariety.ToOverOpensCondition.aEqZero A ψ (hzeroImpl k l ▸ hGH k l) z hz
    simp [hH]
  obtain ⟨z₀, hz₀⟩ := hVneImpl
  have hQ : ∀ k, Q k ∈ idealMvPolynomial_3 L i Ω M := fun k =>
    (mvPolynomialIff_5 _ _ _).2 (evalEqZero_114 hLogBound_36 i mvPowerSeriesPderiv (Q k) hVo hz₀ (hvan k))
  rw [hPeq]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hQ k))

public theorem leAntisymmIdeal : AbelianVarietyCondition_5 := by
  intro hLogBound_36 hhom hAevalEqAlgebraMap_3 logHeightLeNum _ M hM h8Impl K _ A σ Ω U t u N mvPowerSeriesPderiv hA L _ _ _ j i y hσ hy hdescInProof
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap, mvPolynomialIff_5]
    rw [mvPolynomialIff_5] at hP
    intro z
    simpa [eval₂_map] using hP z
  · intro P hP
    have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    have hcont : Continuous fun z => expInProof_2 M Ω z (arithmeticAbelianHeights_5 hM) :=
      (ExistsPartitionApproximatesLinearTheory.differentiableGt mvPowerSeriesPderiv.2 _).continuous
    obtain ⟨z₁, hz₁⟩ := lamBoundAlgebraMap A.dim M Ω mvPowerSeriesPderiv (arithmeticAbelianHeights_5 hM)
    have locInl : IsOpen {z | expInProof_2 M Ω z (arithmeticAbelianHeights_5 hM) ≠ 0} :=
      isOpen_ne_fun hcont continuous_const
    obtain ⟨V, hToOver, hVo, hVneImpl, hD⟩ := existsIsOpen
      (fun c V => ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.functionField)
        (h : Fin n → (Fin A.dim → ℂ) → ℂ), (∀ k, A.ToOverOpensCondition (A.levelMapImpl u N M) (f k) (h k) V) ∧
        ∀ z ∈ V, expInProof_59 hM Ω c z = ∑ k, i (a k) * h k z)
      (fun c V W hW ⟨n, a, f, h, hf, he⟩ =>
        ⟨n, a, f, h, fun k => (hf k).mono hW, fun z hz => he z (hW hz)⟩)
      (fun c V₀ ho hNeInProof => by
        obtain ⟨n, a, f, hallImpl⟩ := logHeightLeNum M hM h8Impl K A σ Ω U t u N mvPowerSeriesPderiv hA L j i y hσ hy hdescInProof c
        obtain ⟨h, V, hV, hVo, hVneImpl, hf, he⟩ := hallImpl V₀ ho hNeInProof
        exact ⟨V, hV, hVo, hVneImpl, n, a, f, h, hf, he⟩)
      locInl ⟨z₁, hz₁⟩
    have hr : ∀ c, FunctionFieldCondition_8 A (A.levelMapImpl u N M) i (Module.finBasis K L) V
        fun z => expInProof_59 hM Ω c z := by
      intro c
      obtain ⟨n, a, f, h, hf, he⟩ := hD c
      exact (sumGt_76 Finset.univ fun k _ =>
        mulGt_120 hσ (hf k) (a k)).congr fun z hz => (he z hz).symm
    have hdisj := (hAevalEqAlgebraMap_3 _ A σ U t u N M hM hA.1 hA.2.1).2.2
    have hθ : ∀ z ∈ V, expInProof_2 M Ω z (arithmeticAbelianHeights_5 hM) ≠ 0 := fun z hz => hToOver hz
    rcases Nat.eq_zero_or_pos A.dim with hg | hg
    · refine toAlgebraLinearIndependent_2 hσ hM mvPowerSeriesPderiv hLogBound_36 hdisj hVo hVneImpl hr hP (fun _ => 1)
        (fun _ _ => one_ne_zero) fun Q _ z _ => ?_
      simp only [expInProof_59, oneIdentity_450 hg, div_one, one_mul]
    · rw [← sum_homogeneousComponent P]
      refine Ideal.sum_mem _ fun e _ => ?_
      refine toAlgebraLinearIndependent_2 hσ hM mvPowerSeriesPderiv hLogBound_36 hdisj hVo hVneImpl hr
        (hhom A.dim M hg ℂ (RingHom.id ℂ) Ω mvPowerSeriesPderiv P hP e)
        (fun z => expInProof_2 M Ω z (arithmeticAbelianHeights_5 hM) ^ e)
        (fun z hz => pow_ne_zero _ (hθ z hz)) fun Q hQ z hz => ?_
      have multinomialInProof_2 : Q.IsHomogeneous e := fun α hα =>
        homogeneousComponent_isHomogeneous e P (hQ α hα)
      rw [← mvPolynomialIdentity_27 i multinomialInProof_2]
      congr 1
      funext c
      rw [expInProof_59, mul_div_cancel₀ _ (hθ z hz)]

end Arithmetic.AbelianHeights

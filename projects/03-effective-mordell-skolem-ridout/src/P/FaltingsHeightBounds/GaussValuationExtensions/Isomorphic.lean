module
public import P.FaltingsHeightBounds.ThetaUniformization.LevelMap
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ENNRealLeSum

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

theorem differentiableGtEval_2 {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ι → E → ℂ) (hf : ∀ c, Differentiable ℂ (f c)) (P : MvPolynomial ι ℂ) :
    Differentiable ℂ fun t => eval (fun c => f c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using differentiable_const a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p c hp => simp only [map_mul, eval_X]; exact hp.mul (hf c)

theorem evalEqZero_186 (hLogBound_36 : MatrixSiegelCondition_22)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ)
    {V : Set (Fin g → ℂ)} (hV : IsOpen V) (hNeInProof : V.Nonempty)
    (h0 : ∀ z ∈ V, eval (fun c => expInProof_2 M τ z c) P = 0) (z : Fin g → ℂ) :
    eval (fun c => expInProof_2 M τ z c) P = 0 := by
  obtain ⟨z₀, hz₀⟩ := hNeInProof
  set φ : ℂ → ℂ := fun t => eval (fun c => expInProof_2 M τ (z₀ + t • (z - z₀)) c) P with hφ
  have hd : Differentiable ℂ φ :=
    differentiableGtEval_2 (fun c t => expInProof_2 M τ (z₀ + t • (z - z₀)) c)
      (fun c => hLogBound_36 g M τ hτ c z₀ (z - z₀)) P
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hd.analyticAt t
  have hcont : Continuous fun t : ℂ => z₀ + t • (z - z₀) := by fun_prop
  have logHeightLeFinrank : φ =ᶠ[nhds 0] 0 := by
    have : (fun t : ℂ => z₀ + t • (z - z₀)) ⁻¹' V ∈ nhds (0 : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hz₀)
    filter_upwards [this] with t ht
    exact h0 _ ht
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) logHeightLeFinrank (Set.mem_univ 1)
  simpa [hφ] using this

theorem evalIdentity_424 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => expInProof_2 M τ z c) P z =
      eval (fun c => expInProof_2 M τ z c) (map i P) := by
  rw [eval_map]
  change Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z (eval₂Hom _ _ P) = _
  rw [MvPolynomial.map_eval₂Hom]
  rfl

theorem mvPolynomialIff_5 {L : Type} [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    P ∈ idealMvPolynomial_3 L i τ M ↔ ∀ z, eval (fun c => expInProof_2 M τ z c) (map i P) = 0 := by
  rw [idealMvPolynomial_3, RingHom.mem_ker, funext_iff]
  simp only [evalIdentity_424, Pi.zero_apply]

theorem pMembership_20 (hLogBound_36 : MatrixSiegelCondition_22) {L : Type} [Field L]
    (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) {V : Set (Fin g → ℂ)} (hV : IsOpen V)
    (hNeInProof : V.Nonempty) (h0 : ∀ z ∈ V, eval (fun c => expInProof_2 M τ z c) (map i P) = 0) :
    P ∈ idealMvPolynomial_3 L i τ M :=
  (mvPolynomialIff_5 i τ P).2 (evalEqZero_186 hLogBound_36 hτ _ hV hNeInProof h0)

section Cone

variable (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M)

abbrev FractionRingMvPolynomialCarrier_4 [(idealMvPolynomial_3 L i τ M).IsPrime] : Type :=
  FractionRing (MvPolynomial (CharZeroDerivationRankGermData g M) L ⧸ idealMvPolynomial_3 L i τ M)

def mvPolynomialInProof_419 [(idealMvPolynomial_3 L i τ M).IsPrime] :
    MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] FractionRingMvPolynomialCarrier_4 M L i τ :=
  (IsScalarTower.toAlgHom L (MvPolynomial (CharZeroDerivationRankGermData g M) L ⧸ idealMvPolynomial_3 L i τ M)
    (FractionRingMvPolynomialCarrier_4 M L i τ)).comp (Ideal.Quotient.mkₐ L (idealMvPolynomial_3 L i τ M))

theorem mvPolynomialInProof_678 [(idealMvPolynomial_3 L i τ M).IsPrime] :
    RingHomKerCondition L i τ M (FractionRingMvPolynomialCarrier_4 M L i τ) (mvPolynomialInProof_419 M L i τ) := by
  ext P
  simp only [RingHom.mem_ker, mvPolynomialInProof_419, AlgHom.coe_comp, Function.comp_apply,
    IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk]
  rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem mvPolynomialIdentity_456 [(idealMvPolynomial_3 L i τ M).IsPrime] (hLogBound_36 : MatrixSiegelCondition_22)
    (hτ : SiegelImpl τ) (P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L) {V : Set (Fin g → ℂ)}
    (hV : IsOpen V) (hNeInProof : V.Nonempty)
    (h : ∀ z ∈ V, eval (fun c => expInProof_2 M τ z c) (map i P) =
      eval (fun c => expInProof_2 M τ z c) (map i Q)) :
    mvPolynomialInProof_419 M L i τ P = mvPolynomialInProof_419 M L i τ Q := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker]
  change P - Q ∈ RingHom.ker (mvPolynomialInProof_419 M L i τ).toRingHom
  rw [show RingHom.ker (mvPolynomialInProof_419 M L i τ).toRingHom = idealMvPolynomial_3 L i τ M from
    mvPolynomialInProof_678 M L i τ]
  exact pMembership_20 hLogBound_36 i hτ _ hV hNeInProof fun z hz => by simp [h z hz]

end Cone


open CategoryTheory AlgebraicGeometry

namespace AbelianVariety

private lemma sectionValueIdentity {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U U' : Y.Opens} (hle : U' ≤ U) (s : Γ(Y, U)) (h : ⊤ ≤ P ⁻¹ᵁ U') :
    sectionValue P U' (Y.presheaf.map (homOfLE hle).op s) = sectionValue P U s := by
  have h' : ⊤ ≤ P ⁻¹ᵁ U := h.trans fun x hx => hle hx
  rw [sectionValue, sectionValue, dif_pos h, dif_pos h']
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma sectionValueIdentity_8 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s s' : Γ(Y, U)) :
    sectionValue P U (s + s') = sectionValue P U s + sectionValue P U s' := by
  simp only [sectionValue, dif_pos h, map_add]

private lemma sectionValueIdentity_6 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s s' : Γ(Y, U)) :
    sectionValue P U (s * s') = sectionValue P U s * sectionValue P U s' := by
  simp only [sectionValue, dif_pos h, map_mul]

variable {F : Type} [Field F] (A : AbelianVariety F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.points σ)

private lemma toOverOpens {U U' : A.toOver.left.Opens} (hU : Nonempty (U : Set A.toOver.left))
    (hU' : Nonempty (U' : Set A.toOver.left)) :
    Nonempty ((U ⊓ U' : A.toOver.left.Opens) : Set A.toOver.left) := by
  obtain ⟨⟨x, hx⟩⟩ := hU
  obtain ⟨⟨x', hx'⟩⟩ := hU'
  obtain ⟨y, hy, hy'⟩ := nonempty_preirreducible_inter U.isOpen U'.isOpen ⟨x, hx⟩ ⟨x', hx'⟩
  exact ⟨⟨y, hy, hy'⟩⟩

theorem ToOverOpensCondition.mono {f : A.functionField} {h : (Fin n → ℂ) → ℂ} {V V' : Set (Fin n → ℂ)}
    (hf : A.ToOverOpensCondition ψ f h V) (hV : V' ⊆ V) : A.ToOverOpensCondition ψ f h V' := by
  obtain ⟨U, hU, s, hs, hvImpl⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => hvImpl z (hV hz)⟩

private lemma ToOverOpensCondition.sumEqRange {f f' : A.functionField} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.ToOverOpensCondition ψ f h V) (hf' : A.ToOverOpensCondition ψ f' h' V)
    (op : ∀ W : A.toOver.left.Opens, Γ(A.toOver.left, W) → Γ(A.toOver.left, W) →
      Γ(A.toOver.left, W))
    (submoduleSystem_5 : ℂ → ℂ → ℂ) (opf : A.functionField → A.functionField → A.functionField)
    (hgerm : ∀ (W : A.toOver.left.Opens) [Nonempty W] (s s' : Γ(A.toOver.left, W)),
      (A.toOver.left.germToFunctionField W).hom (op W s s') =
        opf ((A.toOver.left.germToFunctionField W).hom s)
          ((A.toOver.left.germToFunctionField W).hom s'))
    (hvalImpl : ∀ (W : A.toOver.left.Opens) (P : Spec (.of ℂ) ⟶ A.toOver.left), ⊤ ≤ P ⁻¹ᵁ W →
      ∀ s s' : Γ(A.toOver.left, W),
        sectionValue P W (op W s s') = submoduleSystem_5 (sectionValue P W s) (sectionValue P W s')) :
    A.ToOverOpensCondition ψ (opf f f') (fun z => submoduleSystem_5 (h z) (h' z)) V := by
  obtain ⟨U, hU, s, hs, hvImpl⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  obtain ⟨x⟩ := A.toOverOpens hU hU'
  refine ⟨U ⊓ U', ⟨⟨x.1, x.2⟩⟩, op _ (A.toOver.left.presheaf.map (homOfLE inf_le_left).op s)
    (A.toOver.left.presheaf.map (homOfLE inf_le_right).op s'), ?_, fun z hz => ?_⟩
  · rw [hgerm, ← hs, ← hs']
    simp only [Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
  · have h3 : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(hvImpl z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨h3, ?_⟩
    show submoduleSystem_5 (h z) (h' z) = _
    rw [hvalImpl _ _ h3, sectionValueIdentity _ _ _ h3, sectionValueIdentity _ _ _ h3, (hvImpl z hz).2,
      (hv' z hz).2]

theorem ToOverOpensCondition.add {f f' : A.functionField} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.ToOverOpensCondition ψ f h V) (hf' : A.ToOverOpensCondition ψ f' h' V) :
    A.ToOverOpensCondition ψ (f + f') (h + h') V :=
  hf.sumEqRange A ψ hf' (fun _ => (· + ·)) (· + ·) (· + ·) (fun _ _ _ _ => map_add _ _ _)
    fun _ P hP s s' => sectionValueIdentity_8 P hP s s'

theorem ToOverOpensCondition.mul {f f' : A.functionField} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.ToOverOpensCondition ψ f h V) (hf' : A.ToOverOpensCondition ψ f' h' V) :
    A.ToOverOpensCondition ψ (f * f') (h * h') V :=
  hf.sumEqRange A ψ hf' (fun _ => (· * ·)) (· * ·) (· * ·) (fun _ _ _ _ => map_mul _ _ _)
    fun _ P hP s s' => sectionValueIdentity_6 P hP s s'

theorem algebraMapGt_5 (k : F) (V : Set (Fin n → ℂ)) :
    A.ToOverOpensCondition ψ (algebraMap F A.functionField k) (fun _ => σ k) V := by
  refine ⟨⊤, inferInstance, A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv k), rfl,
    fun z _ => ⟨fun _ _ => trivial, ?_⟩⟩
  have hw : (Additive.toMul (ψ z)).left ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom σ) :=
    Over.w (Additive.toMul (ψ z))
  have htop : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ ⊤ := fun _ _ => trivial
  rw [sectionValue, dif_pos htop]
  have key : ∀ (Q : Spec (.of ℂ) ⟶ Spec (.of F)) (e : ⊤ ≤ Q ⁻¹ᵁ ⊤),
      Q = Spec.map (CommRingCat.ofHom σ) →
      (Scheme.ΓSpecIso (.of ℂ)).hom (Q.appLE ⊤ ⊤ e ((Scheme.ΓSpecIso (.of F)).inv k)) = σ k := by
    rintro Q e rfl
    rw [show (Spec.map (CommRingCat.ofHom σ)).appLE ⊤ ⊤ e =
      (Spec.map (CommRingCat.ofHom σ)).appTop from Scheme.Hom.appLE_eq_app _]
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
    simp
  show σ k = _
  rw [← key _ (fun _ _ => trivial) hw]
  congr 1

theorem ToOverOpensCondition.isomorphicImpl {f : A.functionField} {h h' : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.ToOverOpensCondition ψ f h V) (hf' : A.ToOverOpensCondition ψ f h' V) : ∀ z ∈ V, h z = h' z := by
  obtain ⟨U, hU, s, hs, hvImpl⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  intro z hz
  obtain ⟨x⟩ := A.toOverOpens hU hU'
  have inj := @Scheme.germToFunctionField_injective _ _ (U ⊓ U') ⟨⟨x.1, x.2⟩⟩
  have h3 : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
    fun y hy => ⟨(hvImpl z hz).1 hy, (hv' z hz).1 hy⟩
  have hres : A.toOver.left.presheaf.map (homOfLE (inf_le_left : U ⊓ U' ≤ U)).op s =
      A.toOver.left.presheaf.map (homOfLE (inf_le_right : U ⊓ U' ≤ U')).op s' := by
    apply inj
    simp only [Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
    exact hs.trans hs'.symm
  rw [(hvImpl z hz).2, (hv' z hz).2, ← sectionValueIdentity _ inf_le_left s h3,
    ← sectionValueIdentity _ inf_le_right s' h3, hres]

theorem ToOverOpensCondition.congr {f : A.functionField} {h h' : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.ToOverOpensCondition ψ f h V) (hh : ∀ z ∈ V, h z = h' z) : A.ToOverOpensCondition ψ f h' V := by
  obtain ⟨U, hU, s, hs, hvImpl⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => ⟨(hvImpl z hz).1, (hh z hz).symm.trans (hvImpl z hz).2⟩⟩

theorem algebraMapGtSum {m : ℕ} (c : Fin m → F) (f : Fin m → A.functionField)
    (h : Fin m → (Fin n → ℂ) → ℂ) {V : Set (Fin n → ℂ)}
    (hf : ∀ k, A.ToOverOpensCondition ψ (f k) (h k) V) :
    A.ToOverOpensCondition ψ (∑ k, algebraMap F A.functionField (c k) * f k)
      (fun z => ∑ k, σ (c k) * h k z) V := by
  suffices ∀ s : Finset (Fin m), A.ToOverOpensCondition ψ (∑ k ∈ s, algebraMap F A.functionField (c k) * f k)
      (fun z => ∑ k ∈ s, σ (c k) * h k z) V from this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · simpa using A.algebraMapGt_5 ψ 0 V
  · intro k s hk ih
    rw [Finset.sum_insert hk]
    refine (((A.algebraMapGt_5 ψ (c k) V).mul A ψ (hf k)).add A ψ ih).congr A ψ ?_
    intro z _
    simp [Finset.sum_insert hk]

end AbelianVariety

section hPQInProof

variable {L : Type} [Field L]

def evalInProof_14 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) : ℂ :=
  eval (fun c => expInProof_2 M τ z c) (map i P)

variable {i : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}

@[simp] theorem evalIdentity_491 (P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) :
    evalInProof_14 i τ M (P * Q) z = evalInProof_14 i τ M P z * evalInProof_14 i τ M Q z := by
  simp [evalInProof_14]

@[simp] theorem evalIdentity_464 (P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) :
    evalInProof_14 i τ M (P + Q) z = evalInProof_14 i τ M P z + evalInProof_14 i τ M Q z := by
  simp [evalInProof_14]

@[simp] theorem evalIdentity_385 (a : L) (z : Fin g → ℂ) :
    evalInProof_14 i τ M (C a : MvPolynomial (CharZeroDerivationRankGermData g M) L) z = i a := by
  simp [evalInProof_14]

@[simp] theorem evalEqOne_7 (z : Fin g → ℂ) :
    evalInProof_14 i τ M (1 : MvPolynomial (CharZeroDerivationRankGermData g M) L) z = 1 := by
  simp [evalInProof_14]

@[simp] theorem evalIdentity_285 (c : CharZeroDerivationRankGermData g M) (z : Fin g → ℂ) :
    evalInProof_14 i τ M (X c : MvPolynomial (CharZeroDerivationRankGermData g M) L) z = expInProof_2 M τ z c := by
  simp [evalInProof_14]

variable [(idealMvPolynomial_3 L i τ M).IsPrime]

theorem ringHomIdentity_6 :
    RingHom.ker (mvPolynomialInProof_419 M L i τ) = idealMvPolynomial_3 L i τ M :=
  mvPolynomialInProof_678 M L i τ

theorem mvPolynomialNeZero_77 {Q : MvPolynomial (CharZeroDerivationRankGermData g M) L} {z : Fin g → ℂ}
    (hz : evalInProof_14 i τ M Q z ≠ 0) : mvPolynomialInProof_419 M L i τ Q ≠ 0 := by
  intro h0
  have hmem : Q ∈ idealMvPolynomial_3 L i τ M := by
    rw [← ringHomIdentity_6]
    exact RingHom.mem_ker.2 h0
  exact hz ((mvPolynomialIff_5 i τ Q).1 hmem z)

private lemma evalIdentity_412 {P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L}
    (h : mvPolynomialInProof_419 M L i τ P = mvPolynomialInProof_419 M L i τ Q) (z : Fin g → ℂ) :
    evalInProof_14 i τ M P z = evalInProof_14 i τ M Q z := by
  have hmem : P - Q ∈ idealMvPolynomial_3 L i τ M := by
    rw [← ringHomIdentity_6, RingHom.mem_ker, map_sub, h, sub_self]
  have := (mvPolynomialIff_5 i τ _).1 hmem z
  rw [map_sub, eval_sub, sub_eq_zero] at this
  exact this

variable (i τ M) in
def MvPolynomialMvPolynomialCondition_10 (x : FractionRingMvPolynomialCarrier_4 M L i τ) (w : (Fin g → ℂ) → ℂ) (V : Set (Fin g → ℂ)) :
    Prop :=
  ∃ P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L,
    x = mvPolynomialInProof_419 M L i τ P / mvPolynomialInProof_419 M L i τ Q ∧
      ∀ z ∈ V, evalInProof_14 i τ M Q z ≠ 0 ∧ w z = evalInProof_14 i τ M P z / evalInProof_14 i τ M Q z

variable {x x' : FractionRingMvPolynomialCarrier_4 M L i τ} {w w' : (Fin g → ℂ) → ℂ} {V V' : Set (Fin g → ℂ)}

theorem MvPolynomialMvPolynomialCondition_10.mono (hx : MvPolynomialMvPolynomialCondition_10 M i τ x w V) (h : V' ⊆ V) :
    MvPolynomialMvPolynomialCondition_10 M i τ x w V' := by
  obtain ⟨P, Q, hx, hvImpl⟩ := hx
  exact ⟨P, Q, hx, fun z hz => hvImpl z (h hz)⟩

theorem MvPolynomialMvPolynomialCondition_10.congr (hx : MvPolynomialMvPolynomialCondition_10 M i τ x w V) (h : ∀ z ∈ V, w z = w' z) :
    MvPolynomialMvPolynomialCondition_10 M i τ x w' V := by
  obtain ⟨P, Q, hx, hvImpl⟩ := hx
  exact ⟨P, Q, hx, fun z hz => ⟨(hvImpl z hz).1, (h z hz).symm.trans (hvImpl z hz).2⟩⟩

theorem MvPolynomialMvPolynomialCondition_10.eq (hLogBound_36 : MatrixSiegelCondition_22) (hτ : SiegelImpl τ) (hV : IsOpen V)
    (hNeInProof : V.Nonempty) (hx : MvPolynomialMvPolynomialCondition_10 M i τ x w V) (hx' : MvPolynomialMvPolynomialCondition_10 M i τ x' w V) :
    x = x' := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  obtain ⟨z₀, hz₀⟩ := hNeInProof
  have hQ := mvPolynomialNeZero_77 (hPQ z₀ hz₀).1
  have hQ' := mvPolynomialNeZero_77 (hPQ' z₀ hz₀).1
  rw [div_eq_div_iff hQ hQ', ← map_mul, ← map_mul]
  refine mvPolynomialIdentity_456 M L i τ hLogBound_36 hτ _ _ hV ⟨z₀, hz₀⟩ fun z hz => ?_
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h1Impl, h2'⟩ := hPQ' z hz
  have := h2.symm.trans h2'
  rw [div_eq_div_iff h1 h1Impl] at this
  simpa [evalInProof_14] using this

theorem MvPolynomialMvPolynomialCondition_10.valueCons (hx : MvPolynomialMvPolynomialCondition_10 M i τ x w V)
    (hx' : MvPolynomialMvPolynomialCondition_10 M i τ x w' V) : ∀ z ∈ V, w z = w' z := by
  obtain ⟨P, Q, hx, hPQ⟩ := hx
  obtain ⟨P', Q', hx', hPQ'⟩ := hx'
  intro z hz
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h1Impl, h2'⟩ := hPQ' z hz
  have hQ := mvPolynomialNeZero_77 h1
  have hQ' := mvPolynomialNeZero_77 h1Impl
  have heq : mvPolynomialInProof_419 M L i τ (P * Q') = mvPolynomialInProof_419 M L i τ (P' * Q) := by
    rw [map_mul, map_mul, ← div_eq_div_iff hQ hQ', ← hx, ← hx']
  have := evalIdentity_412 heq z
  rw [evalIdentity_491, evalIdentity_491] at this
  rw [h2, h2', div_eq_div_iff h1 h1Impl, this]

variable (i τ M) in
theorem algebraMapGt_13 (a : L) (V : Set (Fin g → ℂ)) :
    MvPolynomialMvPolynomialCondition_10 M i τ (algebraMap L _ a) (fun _ => i a) V :=
  ⟨C a, 1, by rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes],
    fun z _ => by simp⟩

theorem MvPolynomialMvPolynomialCondition_10.add (hNeInProof : V.Nonempty) (hx : MvPolynomialMvPolynomialCondition_10 M i τ x w V)
    (hx' : MvPolynomialMvPolynomialCondition_10 M i τ x' w' V) : MvPolynomialMvPolynomialCondition_10 M i τ (x + x') (w + w') V := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  obtain ⟨z₀, hz₀⟩ := hNeInProof
  have hQ := mvPolynomialNeZero_77 (hPQ z₀ hz₀).1
  have hQ' := mvPolynomialNeZero_77 (hPQ' z₀ hz₀).1
  refine ⟨P * Q' + Q * P', Q * Q', by rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul],
    fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h1Impl, h2'⟩ := hPQ' z hz
  refine ⟨by simp [h1, h1Impl], ?_⟩
  rw [Pi.add_apply, h2, h2', div_add_div _ _ h1 h1Impl]
  simp

theorem MvPolynomialMvPolynomialCondition_10.mul (hx : MvPolynomialMvPolynomialCondition_10 M i τ x w V)
    (hx' : MvPolynomialMvPolynomialCondition_10 M i τ x' w' V) : MvPolynomialMvPolynomialCondition_10 M i τ (x * x') (w * w') V := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  refine ⟨P * P', Q * Q', by rw [div_mul_div_comm, map_mul, map_mul], fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h1Impl, h2'⟩ := hPQ' z hz
  refine ⟨by simp [h1, h1Impl], ?_⟩
  rw [Pi.mul_apply, h2, h2', div_mul_div_comm]
  simp

theorem algebraMapGtSum_2 (hNeInProof : V.Nonempty) {m : ℕ} (a : Fin m → L)
    (x : Fin m → FractionRingMvPolynomialCarrier_4 M L i τ) (w : Fin m → (Fin g → ℂ) → ℂ)
    (hx : ∀ k, MvPolynomialMvPolynomialCondition_10 M i τ (x k) (w k) V) :
    MvPolynomialMvPolynomialCondition_10 M i τ (∑ k, algebraMap L _ (a k) * x k) (fun z => ∑ k, i (a k) * w k z) V := by
  suffices ∀ s : Finset (Fin m), MvPolynomialMvPolynomialCondition_10 M i τ (∑ k ∈ s, algebraMap L _ (a k) * x k)
      (fun z => ∑ k ∈ s, i (a k) * w k z) V from this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · simpa using algebraMapGt_13 M i τ 0 V
  · intro k s hk ih
    rw [Finset.sum_insert hk]
    refine (((algebraMapGt_13 M i τ (a k) V).mul (hx k)).add hNeInProof ih).congr ?_
    intro z _
    simp [Finset.sum_insert hk]

end hPQInProof

end Arithmetic.AbelianHeights

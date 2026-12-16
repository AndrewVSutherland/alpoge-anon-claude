module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.NatDegreeDistinct
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ProdBound
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.PowBound
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GCondition2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_4
open Polynomial CorollariesLogCotangentCondition_4 PolynomialConditionCondition_2

theorem polynomialCondition_8 : PolynomialCondition_3 1 := fun _ _ => ⟨1, 0, 1, one_ne_zero, by simp⟩

theorem polynomialCondition_9 {P Q : ℤ[X]} (hP : PolynomialCondition_3 P) (hQ : PolynomialCondition_3 Q) :
    PolynomialCondition_3 (P * Q) := by
  intro j hj
  obtain ⟨a, b, R, hR, h⟩ := hP j hj
  obtain ⟨a', b', R', hR', h'⟩ := hQ j hj
  refine ⟨a * a', a * P * b' + b * (a' * Q) + b * b' * (X ^ j - 1), R * R', mul_ne_zero hR hR', ?_⟩
  rw [C_mul, ← h, ← h']
  ring

theorem polynomialCondition_10 {P Q : ℤ[X]} (hP : PolynomialCondition_3 P) (hQ : Q ∣ P) : PolynomialCondition_3 Q := by
  obtain ⟨Q', rfl⟩ := hQ
  intro j hj
  obtain ⟨a, b, R, hR, h⟩ := hP j hj
  exact ⟨a * Q', b, R, hR, by rw [← h]; ring⟩

theorem pNeZero_2 {P : ℤ[X]} (hP : PolynomialCondition_3 P) : P ≠ 0 := by
  rintro rfl
  obtain ⟨a, b, R, hR, h⟩ := hP 1 one_ne_zero
  have := congrArg (eval 1) h
  simp at this
  exact hR this.symm

theorem polynomialConditionProd (l : List ℤ[X]) (h : ∀ P ∈ l, PolynomialCondition_3 P) : PolynomialCondition_3 l.prod := by
  induction l with
  | nil => exact polynomialCondition_8
  | cons P l ih =>
    rw [List.prod_cons]
    exact polynomialCondition_9 (h P List.mem_cons_self) (ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))

theorem wIdentity_45 {W : Type} [AddCommGroup W] (hdivImpl : NumberFieldCondition (⊤ : AddSubgroup W)) {R : ℤ} (hR : R ≠ 0)
    (w : W) : ∃ w', R • w' = w := by
  obtain ⟨w', -, hw'⟩ := hdivImpl R.natAbs (Int.natAbs_ne_zero.2 hR) w (AddSubgroup.mem_top w)
  rcases Int.natAbs_eq R with e | e
  · exact ⟨w', by rw [e, natCast_zsmul]; exact hw'⟩
  · exact ⟨-w', by rw [e, smul_neg, neg_zsmul, neg_neg, natCast_zsmul]; exact hw'⟩

def MatrixDerivationCondition (g : ℕ) (P : ℤ[X]) : Prop :=
  PolynomialCondition_3 P ∧ P.natDegree ≤ 16 * g ^ 3 ∧
    (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ (1 + 16 * g ^ 3 * (16 * g ^ 3))

variable {κ : Type} [Field κ] [IsAlgClosed κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : LawMvPolynomialExistsPointFixingData law V)

omit [IsAlgClosed κ] in
theorem castRingHomDvdExpand (π : Module.End ℤ V) {W : Type} [AddCommGroup W] (s : Module.End ℤ W) (φ : W →+ V)
    (hφ : ∀ w, φ (s w) = π (φ w)) (hdivImpl : NumberFieldCondition (⊤ : AddSubgroup W)) {F₀ : ℤ[X]}
    (hF₀ : Irreducible (F₀.map (Int.castRingHom ℚ))) (hkill : ∀ w, aeval π F₀ (φ w) = 0) {J : ℕ} {ψ : ℤ[X]}
    (hψ : dim c (⇑(aeval (π ^ J) ψ) '' Set.range φ) < dim c (Set.range φ)) :
    F₀.map (Int.castRingHom ℚ) ∣ (expand ℤ J ψ).map (Int.castRingHom ℚ) := by
  by_contra hnd
  obtain ⟨a', b', hab⟩ := (Irreducible.coprime_iff_not_dvd hF₀).2 hnd
  obtain ⟨a, isNonarchimedeanFactorial, hka, ha⟩ := dNeMvPolynomial a'
  obtain ⟨b, cardFactorial, hkbImpl, hb⟩ := dNeMvPolynomial b'
  rw [algebraMap_int_eq] at ha hb
  have hinj : Function.Injective (Polynomial.map (Int.castRingHom ℚ)) := map_injective _ (Int.castRingHom ℚ).injective_int
  have hrel : F₀ * (C cardFactorial * a) + expand ℤ J ψ * (C isNonarchimedeanFactorial * b) = C (isNonarchimedeanFactorial * cardFactorial) := by
    apply hinj
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb, map_mul]
    linear_combination (C (Int.castRingHom ℚ isNonarchimedeanFactorial) * C (Int.castRingHom ℚ cardFactorial)) * hab
  have hsub : Set.range φ ⊆ ⇑(aeval (π ^ J) ψ) '' Set.range φ := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨w', rfl⟩ := wIdentity_45 hdivImpl (mul_ne_zero hka hkbImpl) w
    refine ⟨φ (aeval s (C isNonarchimedeanFactorial * b) w'), ⟨_, rfl⟩, ?_⟩
    have e1 := congrArg (fun P => aeval π P (φ w')) hrel
    simp only [map_add, LinearMap.add_apply] at e1
    rw [map_mul (aeval π) F₀, map_mul (aeval π) (expand ℤ J ψ), Module.End.mul_apply, Module.End.mul_apply,
      aeval_C, Module.algebraMap_end_apply] at e1
    rw [polynomialIdentity_51 s π φ hφ (C cardFactorial * a) w', hkill, zero_add, polynomialIdentity_51 s π φ hφ (C isNonarchimedeanFactorial * b) w',
      expand_aeval] at e1
    rw [e1, map_zsmul]
  have hsup : ⇑(aeval (π ^ J) ψ) '' Set.range φ ⊆ Set.range φ := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨aeval s (expand ℤ J ψ) w, by rw [← polynomialIdentity_51 s π φ hφ, expand_aeval]⟩
  rw [Set.Subset.antisymm hsup hsub] at hψ
  exact lt_irrefl _ hψ

omit [IsAlgClosed κ] in
theorem dimStrictBound_5 (hdegImpl : IntermediateFieldAdjoinCondition_9) {q : ℕ} (π : Module.End ℤ V)
    (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W] (s : Module.End ℤ W)
    (φ : W →+ V) (hφ : ∀ w, φ (s w) = π (φ w)) (hdivImpl : NumberFieldCondition (⊤ : AddSubgroup W))
    (isOfFinAddOrderInProof_6 : ∀ w : W, IsOfFinAddOrder w) (F₀ Q : ℤ[X]) (hkill : ∀ w, aeval π F₀ (aeval π Q (φ w)) = 0)
    (hNeInProof : ∃ w, aeval π Q (φ w) ≠ 0) : dim c (⇑(aeval π F₀) '' Set.range φ) < dim c (Set.range φ) := by
  obtain ⟨CA, -, hCA⟩ := dimStrictBound_2 c hdegImpl φ
  obtain ⟨M, hM0Impl, hM⟩ := existsPolynomialNatDegree c π hπ
  obtain ⟨CK, hNatDegree_4, hCK⟩ := hM F₀.natDegree
  set e := ∑ i ∈ F₀.support, (F₀.coeff i).natAbs
  have he : ∀ i, |F₀.coeff i| < 2 ^ e := by
    intro i
    have h1 : (F₀.coeff i).natAbs ≤ e := by
      by_cases hi : i ∈ F₀.support
      · exact Finset.single_le_sum (f := fun i => (F₀.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hi
      · rw [notMem_support_iff.1 hi]
        simp
    have h2 : (F₀.coeff i).natAbs < 2 ^ e := h1.trans_lt Nat.lt_two_pow_self
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h2
  have hD : 0 < CK * M ^ e := Nat.mul_pos hNatDegree_4 (pow_pos hM0Impl _)
  obtain ⟨l, b, w₀, hl, -, -, hordImpl⟩ := powLtAddOrderOf ((aeval π Q).toAddMonoidHom.comp φ) isOfFinAddOrderInProof_6 hNeInProof
  set k := CA * (CK * M ^ e) ^ dim c (Set.range φ)
  obtain ⟨w, -, hw⟩ := hdivImpl (l ^ k) (pow_ne_zero _ hl.ne_zero) w₀ (AddSubgroup.mem_top _)
  refine hCA (CK * M ^ e) (aeval π F₀).toAddMonoidHom hD (hCK e F₀ le_rfl he) (aeval π Q (φ w))
    ⟨aeval s Q w, (polynomialIdentity_51 s π φ hφ Q w).symm⟩ (hkill w) ?_
  exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hl.two_le k)).trans (hordImpl k w hw)
theorem aevalAevalEqEvalEval (hdegImpl : IntermediateFieldAdjoinCondition_9) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (hPowEqMatrix : factorialInProof_35 law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (f : W →+ V) (hf : ∀ w, f (s w) = π (f w)) (hdivImpl : NumberFieldCondition (⊤ : AddSubgroup W))
    (isOfFinAddOrderInProof_6 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {maxInProof_13 : ℕ}
    (smoothCurve_4 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ maxInProof_13 * m ^ g) (h : ℤ[X])
    (hNeInProof : ∃ w, aeval π h (f w) ≠ 0) : ∃ P : ℤ[X], MatrixDerivationCondition g P ∧
      dim c (Set.range fun w => aeval π (P * h) (f w)) < dim c (Set.range fun w => aeval π h (f w)) := by
  classical
  set g₁ : W →+ V := (aeval π h).toAddMonoidHom.comp f with hg₁
  have hEnd_2 : ∀ w, g₁ (s w) = π (g₁ w) := fun w => by
    change aeval π h (f (s w)) = π (aeval π h (f w))
    rw [hf]
    exact polynomialIdentity_51 π π π.toAddMonoidHom (fun _ => rfl) h (f w)
  obtain ⟨w₁, hw₁⟩ := hNeInProof
  have hex : ∃ k, ∃ F : ℤ[X], PolynomialCondition_3 F ∧ F.natDegree = k ∧ ∀ w, aeval π F (g₁ w) = 0 := by
    obtain ⟨F, hF, hContinuousIdentity⟩ :=
      lawNatDegree (lawPolynomial hdegImpl) κ r n law V c q π hq hπ W s g₁ hEnd_2 hdivImpl isOfFinAddOrderInProof_6 hfin
    exact ⟨_, F, hF, rfl, hContinuousIdentity⟩
  obtain ⟨subringInProof_4, monicInProof_34, hSubringFindSpec, hSubringFindSpec_2⟩ := Nat.find_spec hex
  have hminImpl : ∀ G : ℤ[X], PolynomialCondition_3 G → (∀ w, aeval π G (g₁ w) = 0) → subringInProof_4.natDegree ≤ G.natDegree :=
    fun G hG submoduleInProof_679 => by rw [hSubringFindSpec]; exact Nat.find_min' hex ⟨G, hG, rfl, submoduleInProof_679⟩
  have hSubringDistinct : subringInProof_4 ≠ 0 := pNeZero_2 monicInProof_34
  have hDegreeOfIdentity : subringInProof_4.natDegree ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := natDegree_eq_zero.1 h0
    have ha0 : a ≠ 0 := by rintro rfl; exact hSubringDistinct (by rw [← ha, C_0])
    obtain ⟨w', rfl⟩ := wIdentity_45 hdivImpl ha0 w₁
    apply hw₁
    have h1 := hSubringFindSpec_2 w'
    rw [← ha, aeval_C, Module.algebraMap_end_apply] at h1
    rw [map_zsmul, map_zsmul]
    exact h1
  have hIsUnitIdentity_20 : ¬ IsUnit subringInProof_4.primPart := fun hu =>
    hDegreeOfIdentity (by rw [← natDegree_primPart]; exact natDegree_eq_zero_of_isUnit hu)
  obtain ⟨F₀, hHQWfDvdMonoid, Q', hQ'⟩ := WfDvdMonoid.exists_irreducible_factor hIsUnitIdentity_20 (isPrimitive_primPart subringInProof_4).ne_zero
  have hNatDegreeDistinct_2 : F₀.natDegree ≠ 0 := by
    intro h0
    obtain ⟨p, rfl⟩ := natDegree_eq_zero.1 h0
    exact hHQWfDvdMonoid.not_isUnit (isUnit_C.2 (isPrimitive_primPart subringInProof_4 p ⟨Q', hQ'⟩))
  have hIsPrimitiveIdentity_2 : F₀.IsPrimitive := hHQWfDvdMonoid.isPrimitive hNatDegreeDistinct_2
  set Q := C subringInProof_4.content * Q'
  have hAevalEqDerivation : subringInProof_4 = F₀ * Q := by
    conv_lhs => rw [eq_C_content_mul_primPart subringInProof_4, hQ']
    ring
  have hAevalGtElim : Q ≠ 0 := fun h0 => hSubringDistinct (by rw [hAevalEqDerivation, h0, mul_zero])
  have hDegreeEqWithBot : Q.natDegree < subringInProof_4.natDegree := by
    rw [hAevalEqDerivation, natDegree_mul hIsPrimitiveIdentity_2.ne_zero hAevalGtElim]
    omega
  have hQp : PolynomialCondition_3 Q := polynomialCondition_10 monicInProof_34 ⟨F₀, by rw [hAevalEqDerivation, mul_comm]⟩
  have hPolynomialConditionIdentity_2 : PolynomialCondition_3 F₀ := polynomialCondition_10 monicInProof_34 ⟨Q, hAevalEqDerivation⟩
  have hQne : ∃ w, aeval π Q (g₁ w) ≠ 0 := by
    by_contra! hz
    exact absurd (hminImpl Q hQp hz) (not_le.2 hDegreeEqWithBot)
  have hkill : ∀ w, aeval π F₀ (aeval π Q (g₁ w)) = 0 := fun w => by
    rw [← Module.End.mul_apply, ← map_mul, ← hAevalEqDerivation]
    exact hSubringFindSpec_2 w
  set g₂ : W →+ V := (aeval π Q).toAddMonoidHom.comp g₁
  have hEnd : ∀ w, g₂ (s w) = π (g₂ w) := fun w => by
    change aeval π Q (g₁ (s w)) = π (aeval π Q (g₁ w))
    rw [hEnd_2]
    exact polynomialIdentity_51 π π π.toAddMonoidHom (fun _ => rfl) Q (g₁ w)
  obtain ⟨C₀, hC₀⟩ := natDegreeDistinct c hdegImpl hq hrq hPowEqMatrix π hπ s g₂ hEnd hdivImpl isOfFinAddOrderInProof_6 hfin smoothCurve_4 hQne
  have hirr : Irreducible (F₀.map (Int.castRingHom ℚ)) := by
    rw [← algebraMap_int_eq]
    exact hIsPrimitiveIdentity_2.irreducible_iff_irreducible_map_fraction_map.1 hHQWfDvdMonoid
  obtain ⟨hd, hM⟩ := natDegreeLeCastRingHom hIsPrimitiveIdentity_2 fun J hJImpl => by
    obtain ⟨ψ, finsuppSingle_54, differentiableOnInProof_13, finsuppSingle_55, hψ⟩ := hC₀ J hJImpl
    exact ⟨ψ, finsuppSingle_54, differentiableOnInProof_13, finsuppSingle_55, castRingHomDvdExpand c π s g₂ hEnd hdivImpl hirr hkill hψ⟩
  refine ⟨F₀, ⟨hPolynomialConditionIdentity_2, hd, hM⟩, ?_⟩
  have hrange : (Set.range fun w => aeval π (F₀ * h) (f w)) = ⇑(aeval π F₀) '' Set.range g₁ := by
    rw [← Set.range_comp]
    congr 1
    funext w
    change aeval π (F₀ * h) (f w) = aeval π F₀ (aeval π h (f w))
    rw [map_mul, Module.End.mul_apply]
  rw [hrange]
  exact dimStrictBound_5 c hdegImpl π hπ s g₁ hEnd_2 hdivImpl isOfFinAddOrderInProof_6 F₀ Q hkill hQne

theorem dimEqZero (hdegImpl : IntermediateFieldAdjoinCondition_9) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (hPowEqMatrix : factorialInProof_35 law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (f : W →+ V) (hf : ∀ w, f (s w) = π (f w)) (hdivImpl : NumberFieldCondition (⊤ : AddSubgroup W))
    (isOfFinAddOrderInProof_6 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {maxInProof_13 : ℕ}
    (smoothCurve_4 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ maxInProof_13 * m ^ g) :
    ∀ (d : ℕ) (l : List ℤ[X]), (∀ P ∈ l, MatrixDerivationCondition g P) → dim c (Set.range fun w => aeval π l.prod (f w)) ≤ d →
      ∃ l' : List ℤ[X], (∀ P ∈ l', MatrixDerivationCondition g P) ∧ l'.length ≤ l.length + d + 1 ∧ ∀ w, aeval π l'.prod (f w) = 0 := by
  intro d
  induction d with
  | zero =>
    intro l hl hd
    by_cases hz : ∀ w, aeval π l.prod (f w) = 0
    · exact ⟨l, hl, by omega, hz⟩
    push Not at hz
    obtain ⟨P, -, hP⟩ := aevalAevalEqEvalEval c hdegImpl hq hrq hPowEqMatrix π hπ s f hf hdivImpl isOfFinAddOrderInProof_6 hfin smoothCurve_4 l.prod hz
    omega
  | succ d ih =>
    intro l hl hd
    by_cases hz : ∀ w, aeval π l.prod (f w) = 0
    · exact ⟨l, hl, by omega, hz⟩
    push Not at hz
    obtain ⟨P, hPs, hP⟩ := aevalAevalEqEvalEval c hdegImpl hq hrq hPowEqMatrix π hπ s f hf hdivImpl isOfFinAddOrderInProof_6 hfin smoothCurve_4 l.prod hz
    obtain ⟨l', hl', hlen, hk⟩ := ih (P :: l) (fun Q hQ => by
      rcases List.mem_cons.1 hQ with rfl | hQ
      · exact hPs
      · exact hl Q hQ) (by rw [List.prod_cons]; omega)
    exact ⟨l', hl', by simp only [List.length_cons] at hlen; omega, hk⟩

omit [IsAlgClosed κ] in
open Classical in
theorem dimBound (A : Set V) : dim c A ≤ r + 1 := by
  unfold dim
  exact Nat.findGreatest_le _

end Corollaries.LogCotangent.GPointConditionCondition_4

namespace Corollaries.LogCotangent
open Polynomial GPointConditionCondition_4

theorem lawMax : GPointConditionCondition_4 := by
  intro hdegImpl G G' hJImpl g κ _ _ r n law V _ c q π hq hrq lawMax_2 hπ W _ s f hf hdivImpl isOfFinAddOrderInProof_6 hfin ⟨maxInProof_13, smoothCurve_4⟩
  have hPowEqMatrix : CorollariesLogCotangentCondition_4.factorialInProof_35 law ≤ g := Finset.sup_le fun p _ => lawMax_2 p.1 p.2
  obtain ⟨l, hl, hlen, hkill⟩ := dimEqZero c hdegImpl hq hrq hPowEqMatrix π hπ s f hf hdivImpl isOfFinAddOrderInProof_6 hfin smoothCurve_4 (r + 1) []
    (by simp) (dimBound c _)
  have hg : l.length ≤ g := by simp only [List.length_nil] at hlen; omega
  obtain ⟨hd, hcoefImpl⟩ := prodBound_24 l hg fun P hP => (hl P hP).2
  obtain ⟨hJdImpl, hJcImpl⟩ := powBoundInProof_413 hJImpl g
  exact ⟨l.prod, polynomialConditionProd l fun P hP => (hl P hP).1, ⟨hd.trans hJdImpl, fun i => (hcoefImpl i).trans hJcImpl⟩,
    hkill⟩

end Corollaries.LogCotangent

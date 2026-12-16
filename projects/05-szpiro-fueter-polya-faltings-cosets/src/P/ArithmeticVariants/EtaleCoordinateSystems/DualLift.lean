module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionCondition
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix.EtaleCoordinatesCharZeroCondition
open MvPolynomial Arithmetic.V.EffectiveForm

theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem mulBoundInProof_35 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : 2 * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 * b ≤ (b + 2) ^ 2 := by nlinarith
  exact (h2.trans h1).trans (hG.2 b)

theorem monotoneGtPow_2 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hb.trans (Function.id_le_iterate_of_id_le (fun x => mulLePow_3 hG x) k b'))

theorem exceptionalInProof {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, MvPolynomialBoundedDegreeCondition.boundedDegree h hb, hz⟩

theorem algOfSize {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  exceptionalInProof h hx

theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  simpa using MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem aevalIdentity_89 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (t : σ → A)
    (Q : MvPolynomial σ ℤ) : aeval (fun i => φ (t i)) Q = φ (aeval t Q) :=
  (comp_aeval_apply t φ.toIntAlgHom Q).symm

theorem algOfSizeGtAlgebraMap {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {y : τ → A} {x : A}
    (hx : AlgOfSize g y x) : AlgOfSize g (φ ∘ y) (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  refine ⟨H, hH, hb, ?_⟩
  calc aeval (fun o : Option τ => o.elim (φ x) (φ ∘ y)) H
      = aeval (fun o : Option τ => φ (o.elim x y)) H := by
        refine congrArg (fun t => aeval t H) (funext fun o => ?_); cases o <;> rfl
    _ = 0 := by rw [aevalIdentity_89, hz, map_zero]

theorem mvPolynomialIdentity_16 {K F σ : Type} [Field K] [Field F] (z : PointImpl K F) (t : σ → K) (ht : ∀ i, t i ∈ z.A)
    (Q : MvPolynomial σ ℤ) : aeval t Q ∈ z.A ∧ z.val (aeval t Q) = aeval (fun i => z.val (t i)) Q := by
  let t' : σ → z.A := fun i => ⟨t i, ht i⟩
  have h1 : z.A.subtype (aeval t' Q) = aeval t Q := (aevalIdentity_89 z.A.subtype t' Q).symm
  have hvalImpl : ∀ a : z.A, z.val a = z.φ a := fun a => by
    simp [PointImpl.val, a.2]
  refine ⟨h1 ▸ (aeval t' Q).2, ?_⟩
  rw [← h1, show z.A.subtype (aeval t' Q) = ((aeval t' Q : z.A) : K) from rfl, hvalImpl, ← aevalIdentity_89]
  exact congrArg (fun t => aeval t Q) (funext fun i => (hvalImpl (t' i)).symm)

theorem valueEqZero_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 0 = 0 := by
  simpa using (mvPolynomialIdentity_16 z (fun i : Empty => i.elim) (fun i => i.elim) 0).2

theorem elimIdentity_114 {σ S : Type} (s : σ → S) (y : S) :
    (fun o : Option σ => o.elim y s) ∘ (Sum.elim some fun _ : Unit => none) = Sum.elim s fun _ => y := by
  funext j
  rcases j with k | ⟨⟩ <;> rfl

theorem optionEquivLeftEqAeval_6 {σ S : Type} [CommRing S] (s : σ → S) (x : S)
    (R : MvPolynomial (Option σ) ℤ) :
    ((optionEquivLeft ℤ σ R).map (aeval s).toRingHom).eval x = aeval (fun o => o.elim x s) R := by
  rw [Polynomial.eval_map]
  induction R using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp_all [Polynomial.eval₂_add]
  | mul_X p n hp => cases n <;> simp_all [optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

theorem optionEquivLeftEqPolynomial_2 {σ : Type} (R : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none R) = Polynomial.derivative (optionEquivLeft ℤ σ R) := by
  classical
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    cases n <;> simp [hp, Derivation.leibniz, pderiv_X, optionEquivLeft_X_none, optionEquivLeft_X_some,
      Polynomial.derivative_mul] <;> ring

theorem pderivEqAeval_10 {σ μ F : Type} [Field F] (a : σ → F) (i l : μ) (Q : MvPolynomial (σ ⊕ Unit) ℤ) :
    pderiv l (aeval (Sum.elim (fun k => C (a k)) fun _ => X i) Q : MvPolynomial μ F) =
      aeval (Sum.elim (fun k => C (a k)) fun _ => X i) (pderiv (.inr ()) Q) * pderiv l (X i : MvPolynomial μ F) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul]
  | mul_X p n hp =>
    rcases n with k | ⟨⟩
    · simp [hp, Derivation.leibniz, pderiv_X]
      ring
    · simp [hp, Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs <;> ring

theorem aevalIdentity_710 {σ μ F : Type} [Field F] (a : σ → F) (i : μ) (x : μ → F)
    (Q : MvPolynomial (σ ⊕ Unit) ℤ) :
    aeval x (aeval (Sum.elim (fun k => C (a k)) fun _ => X i) Q : MvPolynomial μ F) =
      aeval (Sum.elim a fun _ => x i) Q := by
  refine ((aevalIdentity_89 (aeval x : MvPolynomial μ F →ₐ[F] F).toRingHom
    (Sum.elim (fun k => C (a k)) fun _ => X i) Q).symm.trans ?_)
  refine congrArg (fun t => aeval t Q) (funext fun j => ?_)
  rcases j with k | ⟨⟩ <;> simp

end Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix.EtaleCoordinatesCharZeroCondition

namespace Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
  Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix.EtaleCoordinatesCharZeroCondition
open Fintype (card)

theorem dualLiftInProof : DualConditionLiftCondition := by
  intro dual ext lift G G' hGG' bGt root X g μ F _ _ _ x f hX hf oneLeExpExp hμ
  classical
  have hG := hGG'.1
  obtain ⟨-, toSInProof, -, -, quotInProof_4, -, -, -, valuationCondition_92, -⟩ := bGt
  obtain ⟨hind, -, htop, hcard, hcs, hws, hTs⟩ := hX
  obtain ⟨hCNotMemAdjoin, hwA, sumCondition_5⟩ := X.mem
  let z₀ : PointImpl X.K F := ⟨X.z.A, (Rat.castHom F).comp X.z.φ⟩
  have hz₀ : ∀ y, z₀.val y = (X.z.val y : F) := by
    intro y
    by_cases hy : y ∈ X.z.A
    · simp [PointImpl.val, hy, z₀]
    · simp [PointImpl.val, hy, z₀]
  have hclos : Subfield.closure (z₀.A : Set X.K) = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    have ha : a ∈ gen (Sum.elim X.c X.w) := by rw [htop]; exact IntermediateField.mem_top
    have hle : (gen (Sum.elim X.c X.w)).toSubfield ≤ Subfield.closure (X.z.A : Set X.K) := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨q, rfl⟩ | ⟨k | k, rfl⟩)
      · rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem _ q
      · exact Subfield.subset_closure (hCNotMemAdjoin k)
      · exact Subfield.subset_closure (hwA k)
    exact hle ha
  let ρ : μ → MvPolynomial (X.ι ⊕ μ) ℤ := fun l => rename (Sum.map id fun _ => l) (f l)
  have hGt_18 : ∀ l, subst (z₀.val ∘ X.w) (ρ l) =
      aeval (Sum.elim (fun k => C (z₀.val (X.w k))) fun _ => MvPolynomial.X l) (f l) := by
    intro l
    simp only [subst, ρ, aeval_rename]
    refine congrArg (fun t => aeval t (f l)) (funext fun j => ?_)
    rcases j with k | ⟨⟩ <;> rfl
  have het : AevalPderivCondition (∅ : Finset μ) (fun i => subst (z₀.val ∘ X.w) (ρ i)) x := by
    refine ⟨fun i _ => ?_, fun v _ hvImpl => ?_⟩
    · beta_reduce
      rw [hGt_18, aevalIdentity_710]
      simpa only [hz₀] using (oneLeExpExp i).1
    · funext i
      have h := hvImpl i (Finset.notMem_empty i)
      simp only [hGt_18, pderivEqAeval_10, map_mul, pderiv_X] at h
      rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl.symm])
        (fun hi => absurd (Finset.mem_univ i) hi)] at h
      simp only [Pi.single_eq_same, map_one, mul_one, aevalIdentity_710, hz₀] at h
      exact (mul_eq_zero.1 h).resolve_right (oneLeExpExp i).2
  obtain ⟨K₁, _, _, x', z, hloc, hHx_2, hx', hrel, -, hadj⟩ :=
    lift X.K F X.ι μ z₀ X.w ∅ ρ x hwA hclos het
  have : CharZero K₁ := charZero_of_injective_algebraMap (algebraMap X.K K₁).injective
  have hAlgebraMapIdentity_196 : ∀ y ∈ X.z.A, algebraMap X.K K₁ y ∈ z.A ∧ z.val (algebraMap X.K K₁ y) = (X.z.val y : F) :=
    fun y hy => ⟨(hHx_2 y hy).1, (hHx_2 y hy).2.trans (hz₀ y)⟩
  have hEvalIdentity_2 : ∀ l, aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => x' l) (f l) = 0 := by
    intro l
    have h := hrel l (Finset.notMem_empty l)
    simp only [ρ, aeval_rename] at h
    exact (congrArg (fun t => aeval t (f l)) (funext fun j => by rcases j with k | ⟨⟩ <;> rfl)).trans h
  let W : μ → Polynomial (MvPolynomial X.ι ℤ) := fun l =>
    optionEquivLeft ℤ X.ι (rename (Sum.elim some fun _ => none) (f l))
  have hW : ∀ l, NatDegreeBoundedDegreeCondition g (W l) := fun l =>
    MvPolynomialBoundedDegreeCondition.optionEquivLeftInProof (MvPolynomialBoundedDegreeCondition.boundedDegreeRename (hf l) _)
  have he : Function.Injective (Sum.elim some fun _ => none : X.ι ⊕ Unit → Option X.ι) := by
    rintro (a | ⟨⟩) (b | ⟨⟩) h <;> simp_all
  have hpd : ∀ Q : MvPolynomial (X.ι ⊕ Unit) ℤ, pderiv none (rename (Sum.elim some fun _ => none) Q) =
      rename (Sum.elim some fun _ => none) (pderiv (.inr ()) Q) := fun Q => pderiv_rename he (Sum.inr ()) Q
  let P : μ → Polynomial K₁ := fun l => (W l).map (aeval fun k => algebraMap X.K K₁ (X.w k)).toRingHom
  have hEvalEqAeval_2 : ∀ l y, (P l).eval y = aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => y) (f l) := by
    intro l y
    rw [optionEquivLeftEqAeval_6, aeval_rename, elimIdentity_114]
  have hDerivativeIdentity_17 : ∀ l y, (P l).derivative.eval y =
      aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => y) (pderiv (.inr ()) (f l)) := by
    intro l y
    rw [Polynomial.derivative_map, ← optionEquivLeftEqPolynomial_2, hpd, optionEquivLeftEqAeval_6, aeval_rename,
      elimIdentity_114]
  have inlInProof_61 : ∀ l (j : X.ι ⊕ Unit), Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) (fun _ => x' l) j ∈ z.A := by
    intro l j
    rcases j with k | ⟨⟩
    exacts [(hAlgebraMapIdentity_196 _ (hwA k)).1, (hx' l).1]
  have hElimIdentity_35 : ∀ l, (fun j : X.ι ⊕ Unit => z.val (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) (fun _ => x' l) j)) =
      Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l := by
    intro l
    funext j
    rcases j with k | ⟨⟩
    exacts [(hAlgebraMapIdentity_196 _ (hwA k)).2, (hx' l).2]
  have hP : ∀ l, P l ≠ 0 := by
    intro l h0
    have h1 := hDerivativeIdentity_17 l (x' l)
    rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero] at h1
    have h2 := (mvPolynomialIdentity_16 z _ (inlInProof_61 l) (pderiv (.inr ()) (f l))).2
    rw [← h1, valueEqZero_2, hElimIdentity_35] at h2
    exact (oneLeExpExp l).2 h2.symm
  let P₀ : μ → Polynomial X.K := fun l => (W l).map (aeval X.w).toRingHom
  have hAlgebraMapIdentity_46 : ∀ l, (P₀ l).map (algebraMap X.K K₁) = P l := by
    intro l
    simp only [P₀, P, Polynomial.map_map]
    exact congrArg (fun φ => (W l).map φ) (RingHom.ext fun q => (aevalIdentity_89 _ X.w q).symm)
  have hIsAlgebraicEqBy_8 : ∀ l, IsAlgebraic X.K (x' l) := by
    intro l
    refine ⟨P₀ l, fun h => hP l ?_, ?_⟩
    · rw [← hAlgebraMapIdentity_46, h, Polynomial.map_zero]
    · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hAlgebraMapIdentity_46, hEvalEqAeval_2]
      exact hEvalIdentity_2 l
  let E₁ : FieldCharZeroCharZeroQuotData := @FieldCharZeroCharZeroQuotData.mk K₁ _ _ (Fin X.m ⊕ Fin X.s) _ (algebraMap X.K K₁ ∘ X.y)
    (hind.map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective)
  have hIsAdmissibleEqMemConsOfMem : ∀ k, AlgOfSize g E₁.y (algebraMap X.K K₁ (X.w k)) := fun k => algOfSizeGtAlgebraMap _ (hws k)
  have hCardinalEqCard : card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  have hAlgOfSizeEqSize : ∀ l, AlgOfSize (G (G g)) E₁.y (x' l) := by
    intro l
    refine root E₁ (G g) (P l) (x' l) (hCardinalEqCard.trans (mulLePow_3 hG g)) (hP l)
      (Polynomial.natDegree_map_le.trans ((hW l).1.trans (mulLePow_3 hG g))) (fun k => ?_) ?_
    · rw [Polynomial.coeff_map]
      exact (toSInProof E₁ g X.ι).1 (fun k => algebraMap X.K K₁ (X.w k)) _ hIsAdmissibleEqMemConsOfMem
        ⟨(W l).coeff k, 1, (hW l).2 k, boundedDegreeMvPolynomial_2 g, by simp, by simp⟩
    · rw [hEvalEqAeval_2]
      exact hEvalIdentity_2 l
  have hIsAlgebraicEqBy_2 : Algebra.IsAlgebraic X.K K₁ := by
    have h1 := IntermediateField.isAlgebraic_adjoin (K := X.K) (S := Set.range x') (by
      rintro _ ⟨l, rfl⟩
      exact (hIsAlgebraicEqBy_8 l).isIntegral)
    refine ⟨fun a => ?_⟩
    have ha : a ∈ IntermediateField.adjoin X.K (Set.range x') := by rw [hadj]; exact IntermediateField.mem_top
    exact IntermediateField.isAlgebraic_iff.1 (h1.isAlgebraic ⟨a, ha⟩)
  let T₁ : Fin X.s → K₁ := algebraMap X.K K₁ ∘ X.T
  have hb₀ : IsTranscendenceBasis X.κ T₁ := X.basis.algebraMap_comp
  let κ₁ : IntermediateField ℚ K₁ := X.κ.map (algebraMap X.K K₁).toRatAlgHom
  have hκ₁ : ∀ y ∈ X.κ, algebraMap X.K K₁ y ∈ κ₁ := fun y hy => ⟨y, hy, rfl⟩
  let φ : X.κ →+* κ₁ :=
    ((algebraMap X.K K₁).comp (algebraMap X.κ X.K)).codRestrict κ₁ fun y => hκ₁ y y.2
  let : Algebra X.κ κ₁ := φ.toAlgebra
  have : IsScalarTower X.κ κ₁ K₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul X.κ κ₁ := (faithfulSMul_iff_algebraMap_injective _ _).2 φ.injective
  have : Algebra.IsIntegral X.κ κ₁ := by
    refine ⟨fun w => ?_⟩
    obtain ⟨y, hy, hyw⟩ := w.2
    have : φ ⟨y, hy⟩ = w := Subtype.ext hyw
    rw [← this]
    exact isIntegral_algebraMap
  have hb₁ : IsTranscendenceBasis κ₁ T₁ := (Algebra.IsIntegral.isTranscendenceBasis_iff X.κ κ₁).1 hb₀
  obtain ⟨D, hDv, hDd⟩ := dual K₁ κ₁ X.s T₁ hb₁
  have fIdentity : ∀ a y, D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y) := by
    intro a
    have h0 := ext X.K X.κ K₁ (Fin X.s) X.T X.basis
      ((D a).compAlgebraMap X.K - (Algebra.linearMap X.K K₁).compDer (X.D a)) (fun y hy => by
        simp [X.vertical a y hy, hDv a _ (hκ₁ y hy)]) fun b => by
        have := hDd a b
        simp only [T₁, Function.comp_apply] at this
        simp [this, X.dual, apply_ite (algebraMap X.K K₁)]
    intro y
    have := congrArg (fun d : Derivation ℚ X.K K₁ => d y) h0
    simpa [sub_eq_zero] using this
  let 𝒯 : TowerConstantsImpl X.K K₁ X.s :=
    { κ := X.κ, T := X.T, basis := X.basis, isAlgebraicAdjoin := hIsAlgebraicEqBy_2, D := D,
      vertical := fun a y hy => hDv a _ (hκ₁ y hy), dual := hDd }
  have hgen : ∀ e ≥ g, Exceptional (G' e) (X.z.val ∘ X.y) ∨ AlgOfSizeCondition e (algebraMap X.K K₁ ∘ X.y) z := by
    intro e he
    refine or_iff_not_imp_left.2 fun hNeInProof f₁ hf₁ => ?_
    let ω : (X.γ ⊕ X.ι) ⊕ (Fin X.s ⊕ μ) → K₁ :=
      Sum.elim (Sum.elim (fun k => algebraMap X.K K₁ (X.c k)) fun k => algebraMap X.K K₁ (X.w k))
        (Sum.elim (fun i => algebraMap X.K K₁ (X.T i)) x')
    let matrixInProof_24 : Fin X.m ⊕ Fin X.s → (X.γ ⊕ X.ι) ⊕ (Fin X.s ⊕ μ) :=
      Sum.elim (fun k => .inl (.inl (X.j k))) fun i => .inr (.inl i)
    have hMatrixIdentity_66 : ω ∘ matrixInProof_24 = E₁.y := by
      funext i
      rcases i with k | i <;> rfl
    have hByIdentity_759 : ∀ i, ω i ∈ z.A := by
      rintro ((k | k) | (i | l))
      exacts [(hAlgebraMapIdentity_196 _ (hCNotMemAdjoin k)).1, (hAlgebraMapIdentity_196 _ (hwA k)).1, (hAlgebraMapIdentity_196 _ (sumCondition_5 i)).1, (hx' l).1]
    have hK : ∀ y : X.K, algebraMap X.K K₁ y ∈ gen ω := by
      intro y
      have hy : y ∈ gen (Sum.elim X.c X.w) := by rw [htop]; exact IntermediateField.mem_top
      have hle : (gen (Sum.elim X.c X.w)).toSubfield ≤ (gen ω).toSubfield.comap (algebraMap X.K K₁) := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro _ (⟨q, rfl⟩ | ⟨k | k, rfl⟩)
        · change algebraMap X.K K₁ (algebraMap ℚ X.K q) ∈ gen ω
          rw [← RingHom.comp_apply, eq_ratCast]
          exact SubfieldClass.ratCast_mem _ q
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inl (.inl k), rfl⟩
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inl (.inr k), rfl⟩
      exact hle hy
    have hGenEqTop_3 : gen ω = ⊤ := by
      refine eq_top_iff.2 fun a _ => ?_
      have hle : (IntermediateField.adjoin X.K (Set.range x')).toSubfield ≤ (gen ω).toSubfield := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro _ (⟨y, rfl⟩ | ⟨l, rfl⟩)
        · exact hK y
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inr (.inr l), rfl⟩
      have ha : a ∈ IntermediateField.adjoin X.K (Set.range x') := by rw [hadj]; exact IntermediateField.mem_top
      exact hle ha
    have hL : g ≤ G (G e) := he.trans ((mulLePow_3 hG e).trans (mulLePow_3 hG _))
    have hfam : E₁.FamImpl (G (G e)) ω := by
      refine ⟨hCardinalEqCard.trans hL, ?_, ?_⟩
      · simp only [Fintype.card_sum]
        have h1 := mulBoundInProof_35 hG e
        have h2 := mulLePow_3 hG (G e)
        simp only [Fintype.card_sum] at hcard
        omega
      · rintro ((k | k) | (i | l))
        · exact algOfSize hL (algOfSizeGtAlgebraMap _ (hcs k))
        · exact algOfSize hL (hIsAdmissibleEqMemConsOfMem k)
        · exact algOfSize hL (algOfSizeGtAlgebraMap _ (hTs i))
        · exact algOfSize (hG.1 (hG.1 he)) (hAlgOfSizeEqSize l)
    obtain ⟨a, b, -, hb, hb0Impl, hab⟩ := quotInProof_4 E₁ (G (G e)) _ ω f₁ hfam
      (algOfSize ((mulLePow_3 hG e).trans (mulLePow_3 hG _)) hf₁) (by rw [hGenEqTop_3]; exact IntermediateField.mem_top)
    obtain ⟨H, hH, boundedDegree_138, hspec⟩ := valuationCondition_92 E₁ (G (G (G e))) _ ω matrixInProof_24 b hMatrixIdentity_66
      (fun i => algOfSize (mulLePow_3 hG _) (hfam.2.2 i)) hb hb0Impl
    have hspImpl : Specialises ω fun i => z.val (ω i) := fun Q hQ => by
      rw [← (mvPolynomialIdentity_16 z ω hByIdentity_759 Q).2, hQ, valueEqZero_2]
    by_cases hbz : z.val (aeval ω b) = 0
    · exfalso
      apply hNeInProof
      have h1 := hspec F (fun i => z.val (ω i)) hspImpl (by rw [← (mvPolynomialIdentity_16 z ω hByIdentity_759 b).2]; exact hbz)
      have h2 : (fun i => z.val (ω i)) ∘ matrixInProof_24 = fun i => Rat.castHom F (X.z.val (X.y i)) := by
        funext i
        rcases i with k | i
        · exact (hAlgebraMapIdentity_196 _ (hCNotMemAdjoin _)).2
        · exact (hAlgebraMapIdentity_196 _ (sumCondition_5 i)).2
      rw [h2, aevalIdentity_89] at h1
      refine exceptionalInProof ?_ ⟨H, hH, boundedDegree_138, (map_eq_zero_iff _ (Rat.castHom F).injective).1 h1⟩
      exact (monotoneGtPow_2 hG (i := 4) (j := 99) (by norm_num) le_rfl).trans (hGG'.2 e)
    · have hinv := hloc _ (mvPolynomialIdentity_16 z ω hByIdentity_759 b).1 hbz
      have hf : f₁ = (aeval ω b)⁻¹ * aeval ω a := by
        rw [← hab, ← mul_assoc, inv_mul_cancel₀ hb0Impl, one_mul]
      rw [hf]
      exact mul_mem hinv (mvPolynomialIdentity_16 z ω hByIdentity_759 a).1
  refine ⟨K₁, inferInstance, inferInstance, inferInstance, 𝒯, x', z, ⟨rfl, rfl⟩, fIdentity, fun l => ⟨?_, (hx' l).2⟩,
    hAlgebraMapIdentity_196, hgen⟩
  exact algOfSize ((monotoneGtPow_2 hG (i := 2) (j := 99) (by norm_num) le_rfl).trans (hGG'.2 g))
    (hAlgOfSizeEqSize l)

end Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix

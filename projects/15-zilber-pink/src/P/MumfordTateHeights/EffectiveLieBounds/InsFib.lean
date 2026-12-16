import P.MumfordTateHeights.EffectiveLieBounds.MkIff
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties NumberField
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition SubValuationSubringCondition ArtinLSeriesCarrier SubNumberFieldCondition NumberFieldSubCondition submoduleField subInProof_28 ht submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition SubNumberFieldCondition_2 kroneckerMapTraceEnd ValuationCondition_3 DimFinrankCondition PrimrecConstCondition idealSpan_2)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
open OptimalSubvarieties.ThetaGaloisOrbits.G (matrixInProof_23 submoduleMatrixMembership vMembership_3 submoduleMatrixIff aMemU submoduleMatrixMembership_2 lieInProof_8 wMembership normalizerIffMul_2 ddImpl atTopElim pp ConeCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem submoduleSubmoduleInclusion_2 (modelInProof_5 : LieSubmoduleSubmoduleCondition_4) {𝔫 𝔪 : Lie (g + r)} {T : Pt (g + r)} (a : OptimalSubvarieties.SubSubmoduleCondition 𝔫 T) (b : OptimalSubvarieties.SubSubmoduleCondition 𝔪 T) (c : 𝔪 ≤ 𝔫.normalizer)
    (d : OptimalSubvarieties.submoduleSubmodule 𝔫 T ⊆ OptimalSubvarieties.submoduleSubmodule 𝔪 T) : OptimalSubvarieties.submoduleSubmodule (𝔫 ⊔ 𝔪) T ⊆ OptimalSubvarieties.submoduleSubmodule 𝔪 T := by
  obtain ⟨-, -, -, e, f⟩ := (modelInProof_5 g r 𝔫 T a).2.2.2.1 𝔪 b
  refine ((modelInProof_5 g r _ T (f c).1).2.2.2.1 𝔪 b).2.2.2.1.2 ?_
  have := (f c).2
  have := e.1 d
  rw [inf_eq_right.2 le_sup_right]
  omega

theorem mulMemIntegralBound_2 {𝔞 𝔟 : Lie g} (h : ∀ a ∈ 𝔞, ∀ b ∈ 𝔟, a * b - b * a ∈ 𝔟) {Y Z : matrixSymplecticGroup g ℂ} (y : Y ∈ OptimalSubvarieties.integralBound 𝔞)
    (z : Z ∈ OptimalSubvarieties.integralBound 𝔟) : Y * Z - Z * Y ∈ OptimalSubvarieties.integralBound 𝔟 :=
  submoduleMatrixMembership_2 (U := 𝔞.toSubmodule) (V := 𝔟.toSubmodule) (W := 𝔟.toSubmodule) h Y y Z z
theorem integralBoundIff_10 {f : Fin g₀ → Fin g} (hf : Function.Injective f) (𝔩 : Lie g) :
    ∃ 𝔠 : Lie g₀, (∀ x, x ∈ 𝔠 ↔ up f x ∈ 𝔩) ∧ ∀ x, x ∈ OptimalSubvarieties.integralBound 𝔠 ↔ up f x ∈ OptimalSubvarieties.integralBound 𝔩 := by
  obtain ⟨𝔠, hc⟩ : ∃ 𝔠 : Lie g₀, ∀ x, x ∈ 𝔠 ↔ up f x ∈ 𝔩 :=
    ⟨lieInProof_8 (fun x => up f x ∈ 𝔩) (by rw [onePointIdentity_2]; exact zero_mem _) (fun x y a b => by rw [updateIdentity_3]; exact add_mem a b)
      (fun c x a => by rw [algebraMapIdentity_30]; exact 𝔩.smul_mem c a)
      (fun x y a b => by rw [subIdentity_45, ← mulIdentity_140 hf, ← mulIdentity_140 hf]; exact wMembership a b), fun _ => Iff.rfl⟩
  exact ⟨𝔠, hc, fun x => by simp only [algebraMapIff_5, hc, castHomTransposeMapEq]⟩
theorem castAddIdentity_14 {f : Fin g₀ → Fin g} {𝔫 : Lie (g + r)} (nil : ConeConditionCastAddCondition f 𝔫) {n : matrixSymplecticGroup (g + r) ℂ} (h : n ∈ OptimalSubvarieties.integralBound 𝔫) (x y) :
    n (Sum.map (Fin.castAdd r ∘ f) (Fin.castAdd r ∘ f) x) y = 0 ∧ n y (Sum.map (Fin.castAdd r ∘ f) (Fin.castAdd r ∘ f) x) = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨A, a, rfl⟩ := h
    obtain ⟨-, -, b, c⟩ := nil A a
    rw [mulEqSubmatrix] at b
    rw [mulEqSubmatrix_3] at c
    exact ⟨Rat.cast_eq_zero.2 (congrFun (congrFun b x) y), Rat.cast_eq_zero.2 (congrFun (congrFun c y) x)⟩
  | zero => exact ⟨rfl, rfl⟩
  | add _ _ _ _ a b => simp [a, b]
  | smul _ _ _ a => simp [a]
theorem matrixMulAssocEq_3 {R : Type} [CommRing R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, h a ≠ f b) (A : matrixSymplecticGroup g₀ R)
    (x y) : up f A (Sum.map h h x) y = 0 ∧ up f A y (Sum.map h h x) = 0 := by
  have a : (evalEqZero_2 R h)ᵀ * up f A = 0 := by simp [up, ← Matrix.mul_assoc, mulEqZero_5 d]
  have b : up f A * evalEqZero_2 R h = 0 := by simp [up, Matrix.mul_assoc, mulEqZero_5 fun x y => (d y x).symm]
  rw [mulEqSubmatrix] at a
  rw [mulEqSubmatrix_3] at b
  exact ⟨congrFun (congrFun a x) y, congrFun (congrFun b y) x⟩
theorem addIdentity_66 {R : Type} [CommRing R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} {X : matrixSymplecticGroup g R}
    (z : ∀ x y, X (Sum.map f f x) (Sum.map h h y) = 0) : up f 1 * X * up h 1 = 0 := by
  have : (evalEqZero_2 R f)ᵀ * (X * evalEqZero_2 R h) = 0 := by rw [mulEqSubmatrix_3, mulEqSubmatrix]; exact Matrix.ext z
  rw [up, up, Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc _ X, Matrix.mul_assoc (evalEqZero_2 R f), this,
    Matrix.mul_zero, Matrix.zero_mul]
theorem natAddIdentity_4 (E : Ext) {𝔫 : Lie ((g₀ + g₁) + r)} (nil : ConeConditionCastAddCondition (Fin.castAdd g₁) 𝔫) {W : Pt ((g₀ + g₁) + r)}
    (maxInProof_2 : W ∈ detEqUniv (g₀ + g₁) r) {A : matrixSymplecticGroup (g₀ + r) ℂ} (n : grImpl W - up (ih r (Fin.castAdd g₁)) A ∈ OptimalSubvarieties.integralBound 𝔫) :
    ofRealIdentity (rankLeMinpoly W) * up (Fin.natAdd g₀) 1 = up (Fin.natAdd g₀) 1 * ofRealIdentity (rankLeMinpoly W) := by
  obtain ⟨v, S, -, e, -⟩ := isSymmEqMatrix_2 E maxInProof_2
  have pu : ∀ x y, grImpl W (Sum.map (Fin.castAdd r) (Fin.castAdd r) x) (Sum.map (Fin.castAdd r) (Fin.castAdd r) y) =
      ofRealIdentity (rankLeMinpoly W) x y := fun x y => congrFun (congrFun
    ((congrArg coeffMembership e).trans ((E.matrixIdentity_5.1 _ r).1 ℂ I 0 0 _ 0 v 0 S 0).2.2.1) x) y
  have d := matrixMulAssocEq_3 (castAddDistinct (r := r) fun (x : Fin g₁) (y : Fin g₀) => (castAddNeNatAdd y x).symm) A
  have z : ∀ x y, ofRealIdentity (rankLeMinpoly W) (Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁) x) (Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀) y) = 0 ∧
      ofRealIdentity (rankLeMinpoly W) (Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀) y) (Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁) x) = 0 :=
    fun x y => by
      have := castAddIdentity_14 nil n x (Sum.map (Fin.castAdd r ∘ Fin.natAdd g₀) (Fin.castAdd r ∘ Fin.natAdd g₀) y)
      rw [Matrix.sub_apply, Matrix.sub_apply, (d y _).1, (d y _).2, sub_zero, sub_zero, ← Sum.map_map, ← Sum.map_map, pu,
        pu] at this
      exact_mod_cast this
  have y1Impl := addIdentity_66 fun x y => (z x y).1
  have y2 := addIdentity_66 fun x y => (z y x).2
  have o := eq_sub_of_add_eq (castAddEqOne (R := ℝ) g₀ g₁)
  rw [o] at y1Impl y2
  linear_combination (norm := noncomm_ring) y1Impl - y2

theorem insFib : ExtTUConditionCondition := by
  intro E modelInProof_5 hCardBound_3 _ hD g₀ g₁ r T₀ imageInProof_22 T₁ T₁' N Y 𝔨 B lieComap B' L 𝔲 t t' a a' hu ins ⟨𝔞, N₀, hN, ad, sz, fib⟩
  have hf := Fin.castAdd_injective g₀ g₁
  have hh := Fin.natAdd_injective g₁ g₀
  have hi := injectiveInProof_35 (r := r) hf
  have sizeInProof := E.matrixIdentity_5.2.2.2.2.1
  have valuationBound := ((hCardBound_3 g₀ r g₀ r).1 imageInProof_22 T₀).1.1 ad.1
  have nil := lieInProof_24 E t.1 hh castAddNeNatAdd
  have base : ∀ X₀ ∈ detEqUniv g₀ r, ∀ X₁ ∈ detEqUniv g₁ r, grImpl (morSubalgebraEndGt X₀ X₁) - up (ih r (Fin.castAdd g₁)) (grImpl X₀) =
      up (ih r (Fin.natAdd g₀)) (grImpl X₁ - I • OptimalSubvarieties.toC (submatrixIdentity_2 g₁ r)) := fun X₀ x X₁ y => by
    rw [((hD g₀ g₁ r).1 X₀ x X₁ y).2.2.2.2.1, subIdentity_45, algebraMapIdentity_30, ← toCIdentity_17, submatrixIdentity_2, submatrixIdentity_2, mulIdentity_155, onePointIdentity_2, Matrix.mul_zero]
    abel
  have sumLeMul := (integralBoundIff_6 (injectiveInProof_35 hh)).2 ⟨_, toCMemIntegralBound_4 E t.1 a, base _ valuationBound.2 _ a.1⟩
  have na' := (integralBoundIff_6 (injectiveInProof_35 hh)).2 ⟨_, toCMemIntegralBound_4 E t'.1 a', base _ valuationBound.1 _ a'.1⟩
  have measureInProof_2 := ((hD g₀ g₁ r).1 _ valuationBound.2 _ a.1).1
  have ma' := ((hD g₀ g₁ r).1 _ valuationBound.1 _ a'.1).1
  have gb : ∀ {G : ℕ} {X X' : Pt (G + r)}, X ∈ detEqUniv G r → X' ∈ detEqUniv G r →
      boundedDegreeMembership X X' ∈ detEqUniv _ _ ∧ grImpl (boundedDegreeMembership X X') = rootMultiplicityEqD (grImpl X) (grImpl X') := fun x y =>
    ⟨((hCardBound_3 _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((hCardBound_3 _ r _ r).1 _ _).2.2 (((hCardBound_3 _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  obtain ⟨𝔮, par, z, isAdicCompleteIdeal⟩ := integralBoundIff_3 hf nil (lieInProof_24 E t'.1 hh castAddNeNatAdd) ad.2.1 (prodLeDegree sz (Nat.le_add_left N₀ N))
    (wordInProof (lieToSubmodule (injectiveInProof_35 hh) (toSubmoduleInProof_5 E t)) (Nat.le_add_right N N₀))
    (wordInProof (lieToSubmodule (injectiveInProof_35 hh) (toSubmoduleInProof_5 E t')) (Nat.le_add_right N N₀))
  refine ⟨𝔮, N + N₀, by push_cast; linarith, ⟨(gb ma' measureInProof_2).1, par, (gb ma' measureInProof_2).2 ▸ (isAdicCompleteIdeal _ _).2
    ⟨_, _, (gb valuationBound.1 valuationBound.2).2 ▸ ad.2.2, na', sumLeMul⟩⟩, z, fun U ⟨mU, hU⟩ W maxInProof_2 addLtR => ?_⟩
  obtain ⟨A', A, hA, n', n⟩ := (isAdicCompleteIdeal _ _).1 ((gb mU maxInProof_2).2 ▸ addLtR.2.2)
  have subIsSymm := submoduleMemSup hu t.1.2.1
  have affineInProof : detNeAlgebraMap g₀ L ≤ detNeAlgebraMap g₀ (𝔲 ⊔ L) := fun _ x =>
    ((isUnitIff E).1 x).elim fun S s => (isUnitIff E).2 ⟨S, Submodule.mem_sup_right s.1, s.2⟩
  obtain ⟨X', mX', rfl, hHmonoIdentity_3⟩ : ∃ X' ∈ detEqUniv g₀ r, grImpl X' = A' ∧ grImpl X' - grImpl imageInProof_22 ∈ OptimalSubvarieties.integralBound (detNeAlgebraMap g₀ (𝔲 ⊔ L)) := by
    obtain ⟨S, s, e⟩ := (integralBoundIffSubmoduleMatrix E).1 hU
    have x : A' - grImpl imageInProof_22 ∈ OptimalSubvarieties.integralBound (detNeAlgebraMap g₀ (𝔲 ⊔ L)) := by
      have := add_mem ((integralBoundIffSubmoduleMatrix E (g := g₀)).2 ⟨S, submoduleMatrixBound_2 le_sup_left s, rfl⟩)
        (integralBoundBound_2 affineInProof (integralBoundMembership_13 E t'.1 hh castAddNeNatAdd (sub_mem na' n')))
      have e' := congrArg (totalDegreeIffEval (ih r (Fin.castAdd g₁))) e
      rw [mulIdentity_767, map_zero, Matrix.mul_zero] at e'
      rw [← e'] at this
      simp only [map_sub, aIdentity_75 hi] at this
      convert this using 1
      abel
    obtain ⟨S', s', e'⟩ := (integralBoundIffSubmoduleMatrix E).1 x
    obtain ⟨X', y, w⟩ := polynomialEqEval E valuationBound.1 (isSymmInProof_3 subIsSymm s')
    have : grImpl X' = A' := by rw [w, ← e', add_sub_cancel]
    exact ⟨X', y, this, this ▸ x⟩
  obtain ⟨X, gMemIdeal, rfl⟩ : ∃ X ∈ detEqUniv g₀ r, grImpl X = A := by
    obtain ⟨X₀, x₀, X₁, x₁, rfl⟩ := (hD g₀ g₁ r).2 W maxInProof_2 (natAddIdentity_4 E nil maxInProof_2 n)
    obtain ⟨v₁, S₁, s₁, -, e₁⟩ := isSymmEqMatrix_2 E x₁
    obtain ⟨S₂, s₂, e₂⟩ := (integralBoundIffSubmoduleMatrix E).1 (integralBoundMembership_13 E t.1 hh castAddNeNatAdd n)
    obtain ⟨X, x, w⟩ := polynomialEqEval E x₀ (s₁.sub (isSymmInProof_3 t.1.2.1 s₂))
    have e3Impl := congrArg (totalDegreeIffEval (ih r (Fin.castAdd g₁))) (base _ x₀ _ x₁)
    rw [e₁, mulIdentityMatrixEq_3 castAddNeNatAdd] at e3Impl
    rw [map_sub, aIdentity_75 hi] at e₂ e3Impl
    refine ⟨X, x, w.trans ?_⟩
    have := existsAevalCompAevalApply (0 : ℂ) 0 0 0 (0 : OptimalSubvarieties.subringInProof_9 g₀ r ℂ) 0 S₁ S₂ E.matrixIdentity_5.1
    simp only [sub_self] at this
    rw [← this, ← e₂, ← e3Impl]
    abel
  have hFibIdentity := (fib X' ⟨mX', hHmonoIdentity_3⟩ X gMemIdeal ⟨(gb mX' gMemIdeal).1, ad.2.1, (gb mX' gMemIdeal).2 ▸ hA⟩).2
  obtain ⟨p1, p2, -, -, -, p3Impl⟩ := (sizeInProof g₀ r).2.2 T₀ valuationBound.2
  obtain ⟨q1Impl, -, q2Impl, q3Impl, -, q4Impl⟩ := (sizeInProof _ r).2.2 _ measureInProof_2
  have existsIsUnitFactorial_2 : ∀ x ∈ lieInProof_16 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L), LowLieCondition x := fun x y => ThetaGaloisOrbits.G.aevalIff_7.2 ⟨0, (nil x y).1⟩
  have inlEqMvPolynomial : OptimalSubvarieties.SubSubmoduleCondition (lieInProof_16 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L)) (morSubalgebraEndGt T₀ T₁) := ⟨measureInProof_2, existsIsUnitFactorial_2, fun x y => by
    have := add_mem (mulMemIntegralBound_2 (isNilpotentInProof_7 hf nil p1.2.1) ((integralBoundIff_6 hi).2 ⟨_, p1.2.2, rfl⟩) (toCMemIntegralBound_2 y))
      (mulMemIntegralBound_2 (fun _ a _ b => wMembership a b) sumLeMul (toCMemIntegralBound_2 y))
    convert this using 1
    noncomm_ring⟩
  have euImpl : ∀ S : subalgebraInProof_3 r ℚ, up (ih r (Fin.castAdd g₁)) (analyticAtIdentity 0 0 (0 : OptimalSubvarieties.subringInProof_9 g₀ r ℚ) S) = analyticAtIdentity 0 0 0 S := fun S => by
    rw [mulIdentity_155, onePointIdentity_2, Matrix.mul_zero]
  refine submoduleSubmoduleInclusion_2 modelInProof_5 inlEqMvPolynomial (q2Impl _ (q4Impl 𝔲 hu).1).1 (sup_le ((q3Impl _ existsIsUnitFactorial_2).1 inlEqMvPolynomial) fun x y => normalizerIffMul_2.2 ?_)
    (fun x y => ⟨y.1, integralBoundBound_2 le_sup_left (ins y).2⟩) ⟨maxInProof_2, ?_⟩
  · obtain ⟨S, s, rfl⟩ := (isUnitIff E).1 y
    exact isNilpotentInProof_7 hf nil (p3Impl 𝔲 hu).2.1.2.1 _ ((lieIff_3 hi).2 ⟨_, (isUnitIff E).2 ⟨S, s, rfl⟩, (euImpl S).symm⟩)
  obtain ⟨𝔠, hc, cc⟩ := integralBoundIff_10 hi (lieInProof_16 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ⊔ lieInProof_2 𝔲 (morSubalgebraEndGt T₀ T₁))
  have l1 : lieInProof_16 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ≤ _ ⊔ lieInProof_2 𝔲 (morSubalgebraEndGt T₀ T₁) := le_sup_left
  have l2Impl : lieInProof_2 𝔲 (morSubalgebraEndGt T₀ T₁) ≤ lieInProof_16 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ⊔ _ := le_sup_right
  have expLeNorm : detNeAlgebraMap (g₀ + g₁) 𝔲 ≤ lieInProof_2 𝔲 (morSubalgebraEndGt T₀ T₁) := le_sup_right
  have le : lieInProof_2 (𝔲 ⊔ L) T₀ ≤ 𝔠 := sup_le (p2 _ ((cc _).2 (by
    simpa using sub_mem (integralBoundBound_2 l2Impl (q4Impl 𝔲 hu).1.2.2) (integralBoundBound_2 l1 sumLeMul)))) fun x y => by
    obtain ⟨_, s0, rfl⟩ := (isUnitIff E).1 y
    obtain ⟨S, s, S', s', rfl⟩ := Submodule.mem_sup.1 s0
    have := addIdentity_33 (0 : ℚ) 0 0 0 (0 : OptimalSubvarieties.subringInProof_9 (g₀ + g₁) r ℚ) 0 S S' E.matrixIdentity_5.1
    simp only [add_zero] at this
    refine (hc _).2 ?_
    rw [euImpl, ← this]
    exact add_mem (l2Impl (expLeNorm ((isUnitIff E).2 ⟨S, s, rfl⟩))) (l1
      ((lieIff_3 (injectiveInProof_35 hh)).2 ⟨_, (iffMkIffToC E t.1).2 ⟨0, zero_mem _, 0, zero_mem _, S', s', rfl⟩, by
        rw [mulIdentity_155, onePointIdentity_2, Matrix.mul_zero]⟩))
  have := add_mem ((cc _).1 (integralBoundBound_2 le hFibIdentity)) (integralBoundBound_2 l1 (sub_mem n sumLeMul))
  convert this using 1
  rw [subIdentity_45]
  abel
end OptimalSubvarieties.EffectiveLieBounds

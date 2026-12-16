module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArgConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.MvPolynomialPolynomialRootClsData
open MvPolynomial NumberField

section Values
variable {K F : Type} [Field K] [Field F] (z : PointImpl K F)

theorem pointEq {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem algebraMapInProof_2 {y y' : K} (h : y ∈ z.A) (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [pointEq z (mul_mem h h'), pointEq z h, pointEq z h', ← map_mul]
  rfl

theorem mapNegNegMemEq {y : K} (h : y ∈ z.A) : z.val (-y) = -z.val y := by
  rw [pointEq z (neg_mem h), pointEq z h, ← map_neg]
  rfl

theorem valuationEqOne : z.val 1 = 1 := by
  rw [pointEq z z.A.one_mem]
  exact map_one z.φ

theorem subtypeIdentity_11 (y : z.A) : z.val (z.A.subtype y) = z.φ y := dif_pos y.2

theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem]
  exact map_zero z.φ

end Values

section nodeInProof_10
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem wittVectorEqDerivation (k : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    k (derivationInProof_2 c x f) = derivationInProof_2 (k ∘ c) (k ∘ x) f := by
  simp only [derivationInProof_2, coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim, RingHom.ext_int (k.comp (Int.castRingHom S)) (Int.castRingHom S')]

theorem elimIdentity (k : S →+* S') (c : γ → S) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    k (evalDerivation c x Θ a) = evalDerivation (k ∘ c) (k ∘ x) (k Θ) a := by
  unfold evalDerivation
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun f => wittVectorEqDerivation k c x f

theorem mvPolynomialIdentity_7 (k : S →+* S') (c : γ → S) (g : MvPolynomial γ ℤ) : k (aeval c g) = aeval (k ∘ c) g := by
  rw [aeval_def, aeval_def, eval₂_comp_left, RingHom.ext_int (k.comp (algebraMap ℤ S)) (algebraMap ℤ S')]

end nodeInProof_10

section MatrixSpanCondition
variable {K F γ ι : Type} [Field K] [Field F] (z : PointImpl K F) (c : γ → K) (x : ι → K)
  (hc : ∀ g, c g ∈ z.A) (hx : ∀ i, x i ∈ z.A)
include hc hx

theorem derivationIdentity_24 (f : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationInProof_2 c x f ∈ z.A ∧ z.val (derivationInProof_2 c x f) = derivationInProof_2 (z.val ∘ c) (z.val ∘ x) f := by
  have e := wittVectorEqDerivation z.A.subtype (fun g => (⟨c g, hc g⟩ : z.A)) (fun i => (⟨x i, hx i⟩ : z.A)) f
  rw [show (z.A.subtype ∘ fun g => (⟨c g, hc g⟩ : z.A)) = c from funext fun _ => rfl,
    show (z.A.subtype ∘ fun i => (⟨x i, hx i⟩ : z.A)) = x from funext fun _ => rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [subtypeIdentity_11, wittVectorEqDerivation, show (z.φ ∘ fun g => (⟨c g, hc g⟩ : z.A)) = z.val ∘ c from funext fun g => (pointEq z (hc g)).symm,
    show (z.φ ∘ fun i => (⟨x i, hx i⟩ : z.A)) = z.val ∘ x from funext fun i => (pointEq z (hx i)).symm]

theorem elimIdentitySubtypeMem (Θ : K) (hΘ : Θ ∈ z.A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalDerivation c x Θ a ∈ z.A ∧ z.val (evalDerivation c x Θ a) = evalDerivation (z.val ∘ c) (z.val ∘ x) (z.val Θ) a := by
  have e := elimIdentity z.A.subtype (fun g => (⟨c g, hc g⟩ : z.A)) (fun i => (⟨x i, hx i⟩ : z.A)) ⟨Θ, hΘ⟩ a
  rw [show (z.A.subtype ∘ fun g => (⟨c g, hc g⟩ : z.A)) = c from funext fun _ => rfl,
    show (z.A.subtype ∘ fun i => (⟨x i, hx i⟩ : z.A)) = x from funext fun _ => rfl,
    show z.A.subtype ⟨Θ, hΘ⟩ = Θ from rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [subtypeIdentity_11, elimIdentity, show (z.φ ∘ fun g => (⟨c g, hc g⟩ : z.A)) = z.val ∘ c from funext fun g => (pointEq z (hc g)).symm,
    show (z.φ ∘ fun i => (⟨x i, hx i⟩ : z.A)) = z.val ∘ x from funext fun i => (pointEq z (hx i)).symm,
    ← pointEq z hΘ]

end MatrixSpanCondition

theorem mvPolynomialIdentity_3 {K F γ : Type} [Field K] [Field F] (z : PointImpl K F) (c : γ → K) (hc : ∀ g, c g ∈ z.A)
    (g : MvPolynomial γ ℤ) : aeval c g ∈ z.A ∧ z.val (aeval c g) = aeval (z.val ∘ c) g := by
  have e := mvPolynomialIdentity_7 z.A.subtype (fun j => (⟨c j, hc j⟩ : z.A)) g
  rw [show (z.A.subtype ∘ fun j => (⟨c j, hc j⟩ : z.A)) = c from funext fun _ => rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [subtypeIdentity_11, mvPolynomialIdentity_7, show (z.φ ∘ fun j => (⟨c j, hc j⟩ : z.A)) = z.val ∘ c from funext fun j => (pointEq z (hc j)).symm]

theorem equivIdentity_52 {K : Type} [Field K] [CharZero K] {s : ℕ} (d : Fin s → Derivation ℚ K K) (u : Fin s → K)
    (π : Equiv.Perm (Fin s)) : matrixDet_2 d (u ∘ π) = ((Equiv.Perm.sign π : ℤ) : K) * matrixDet_2 d u := by
  unfold matrixDet_2
  exact Matrix.det_permute' π (Matrix.of fun a i => d a (u i) / u i)

theorem equivIdentityUnitsEqOneOrEq {K : Type} [Field K] [CharZero K] {s : ℕ} (d : Fin s → Derivation ℚ K K)
    (u : Fin s → K) (π : Equiv.Perm (Fin s)) : matrixDet_2 d (u ∘ π) = matrixDet_2 d u ∨ matrixDet_2 d (u ∘ π) = -matrixDet_2 d u := by
  rw [equivIdentity_52]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

theorem modelGate : ArgConditionCondition := by
  intro model 𝒟 gate X hs B _ ξ _ hξ
  classical
  obtain ⟨t, hgen⟩ := X.contractionInProof
  let c : {y // y ∈ t} → X.K := Subtype.val
  have hκ : X.κ = IntermediateField.adjoin ℚ (Set.range c) := by
    rw [← hgen]
    congr 1
    ext y
    simp [c]
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, elimPos, hcomplete, hdl, hW, hOneIdentity_13, hph, hfr⟩ := model X hs _ c hκ B ξ hξ
  choose node perm hπ using hfr
  let G : Finset X.K := t ∪ Finset.univ.image X.T ∪ {ϑ, (derivationInProof_2 c X.T 𝓜.dl)⁻¹} ∪ Finset.univ.image v ∪
    Finset.univ.image (fun p : B × Fin X.s => ξ p.1 p.2) ∪ Finset.univ.image (fun β => matrixDet_2 X.D (ξ β))
  refine ⟨t, G, fun y hy => ?_, fun y hy => by simp [G, hy], fun i => by simp [G], ?_⟩
  · rw [← hgen]
    exact IntermediateField.subset_adjoin ℚ _ hy
  intro δ hδ C
  obtain ⟨e, he⟩ := gate _ Φ B' X.s 𝓜 (evalEqZero_4 c) hs elimPos hcomplete δ hδ C
  refine ⟨e, fun d hd r hr => ?_⟩
  obtain ⟨ρ, hρ, hF⟩ := he d hd r hr
  refine ⟨ρ, hρ, fun F _ _ hdegImpl z J hA hdisc hS hC a b hsum => ?_⟩
  have hc : ∀ g, c g ∈ z.A := fun g => hA _ (by simp [G, c])
  have hT : ∀ i, X.T i ∈ z.A := fun i => hA _ (by simp [G])
  have hValuePos_4 : ϑ ∈ z.A := hA _ (by simp [G])
  have hinv : (derivationInProof_2 c X.T 𝓜.dl)⁻¹ ∈ z.A := hA _ (by simp [G])
  have hvImpl : ∀ f, v f ∈ z.A := fun f => hA _ (by simp [G])
  have hL : ∀ β, matrixDet_2 X.D (ξ β) ∈ z.A := fun β => hA _ (by simp [G])
  obtain ⟨hMulEqMulMem_2, hDerivationIdentity_20⟩ := derivationIdentity_24 z c X.T hc hT 𝓜.dl
  have hDualIdentity : derivationInProof_2 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← hDerivationIdentity_20]
    intro h0
    have h1 := algebraMapInProof_2 z hMulEqMulMem_2 hinv
    rw [mul_inv_cancel₀ hdl, valuationEqOne, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hsatImpl : AevalCondition_2 (evalEqZero_4 c) (z.val ∘ c) := by
    intro g hg
    rw [← (mvPolynomialIdentity_3 z c hc g).2, (RingHom.mem_ker).1 hg, valueEqZero_2]
  have hW' : evalDerivation (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (elimIdentitySubtypeMem z c X.T hc hT ϑ hValuePos_4 𝓜.W).2, hW, valueEqZero_2]
  have hElimIdentity_8 : ∀ f, derivationInProof_2 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      evalDerivation (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← hDerivationIdentity_20, ← (elimIdentitySubtypeMem z c X.T hc hT ϑ hValuePos_4 (𝓜.el f)).2, ← hOneIdentity_13 f, Function.comp_apply,
      algebraMapInProof_2 z hMulEqMulMem_2 (hvImpl f)]
  have hj : ∀ β, (z.val (v (𝓜.primrecGtUnpair_2 (node β))))⁻¹ = z.val (matrixDet_2 X.D (ξ β)) ∨
      (z.val (v (𝓜.primrecGtUnpair_2 (node β))))⁻¹ = -z.val (matrixDet_2 X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases equivIdentityUnitsEqOneOrEq X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← algebraMapInProof_2 z (hvImpl _) (hL β), h1, valuationEqOne]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← mapNegNegMemEq z (hL β), ← algebraMapInProof_2 z (hvImpl _) (neg_mem (hL β)), h1, valuationEqOne]
  have hw : ∀ (w : AbsoluteValue F ℝ) β,
      w (z.val (v (𝓜.primrecGtUnpair_2 (node β))))⁻¹ = w (z.val (matrixDet_2 X.D (ξ β))) := by
    intro w β
    rcases hj β with h | h <;> rw [h]
    exact w.map_neg _
  have hInfinitePlace_6 : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.primrecGtUnpair_2 (node β))))⁻¹ = p (z.val (matrixDet_2 X.D (ξ β))) := fun p β => hw p.1 β
  have hFinitePlace_6 : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.primrecGtUnpair_2 (node β))))⁻¹ = p (z.val (matrixDet_2 X.D (ξ β))) := fun p β => hw p.1 β
  have hcondImpl : ∀ (w : FinitePlace F) β,
      (∃ i, w (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, w (z.val (ξ β i)) ≠ 1 := by
    intro w β
    have h : ∀ i, v (𝓜.fr (node β) i) = ξ β (perm β i) := fun i => congrFun (hπ β) i
    simp only [h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(perm β).symm i, by simpa using hi⟩
  have hsum' : infinitePlaceMult (fun β => (z.val (v (𝓜.primrecGtUnpair_2 β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i))) (node ∘ a)
      (node ∘ b) = infinitePlaceMult (fun β => z.val (matrixDet_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
    unfold infinitePlaceMult
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Function.comp_apply]
      rw [hInfinitePlace_6]
    · refine finsum_congr fun w => ?_
      simp only [Function.comp_apply]
      rw [hFinitePlace_6]
      congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((hcondImpl w (b w)).1 h1) h2
      · exact absurd ((hcondImpl w (b w)).2 h2) h1
      · rfl
  exact hF F hdegImpl J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v) hdisc hsatImpl (fun g => hS _ g.2)
    (hC _ (by simp [G])) (fun f => hC _ (by simp [G])) hDualIdentity hW' hElimIdentity_8 (node ∘ a) (node ∘ b) (hsum.trans_eq hsum'.symm)

end Arithmetic.V.MvPolynomialPolynomialRootClsData

import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.MatrixGtEval
import P.EffectiveAbelianVarieties.ComplexTori.LawMvPolynomialIsWeightedData

namespace ComplexTori.T

open CategoryTheory AlgebraicGeometry Matrix AlgebraicNumberSetting ThetaCharacteristics.K ChartsAndUniformization Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : snocLast} {e : AlgebraicNumbers →+* ℂ} {B : OverSpecGrpGaloisData M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ AllData.Pt B (e.comp (algebraMap M AlgebraicNumbers))} {σ : RingAut ℂ}

theorem dotProductMulVecVecMulTransposeEq_4 {k : Type} [CommRing k] (A : Matrix (Fin g) (Fin g) k) (u v : Fin g → k) :
    A *ᵥ u ⬝ᵥ v = u ⬝ᵥ Aᵀ *ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem sumIdentity_840 {m : ℕ} {r : ℂ} (F : Matrix (Fin g) (Fin g) ℂ)
    (A A' : Fin m → Matrix (Fin g) (Fin g) ℂ)
    (h : ∀ i u v, A i *ᵥ u ⬝ᵥ F *ᵥ v = u ⬝ᵥ F *ᵥ A' i *ᵥ v)
    (h' : ∀ v, ∑ i, A' i *ᵥ A' i *ᵥ v = (2 * r) • v) {u v : Fin m → Fin g → ℂ} {μ η : Fin g → ℂ}
    (hu : r • μ = ∑ i, A i *ᵥ u i) (hvImpl : r • η = ∑ i, A' i *ᵥ v i) :
    ∑ i, (u i - A i *ᵥ μ) ⬝ᵥ F *ᵥ (v i - A' i *ᵥ η) = ∑ i, u i ⬝ᵥ F *ᵥ v i := by
  have e₁ : ∑ i, u i ⬝ᵥ F *ᵥ A' i *ᵥ η = r * μ ⬝ᵥ F *ᵥ η := by
    simp only [← h]
    rw [← sum_dotProduct, ← hu, smul_dotProduct, smul_eq_mul]
  have e₂ : ∑ i, A i *ᵥ μ ⬝ᵥ F *ᵥ v i = r * μ ⬝ᵥ F *ᵥ η := by
    simp only [h]
    rw [← dotProduct_sum, ← mulVec_sum, ← hvImpl, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have e₃ : ∑ i, A i *ᵥ μ ⬝ᵥ F *ᵥ A' i *ᵥ η = 2 * r * μ ⬝ᵥ F *ᵥ η := by
    simp only [h]
    rw [← dotProduct_sum, ← mulVec_sum, h', mulVec_smul, dotProduct_smul, smul_eq_mul]
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, Finset.sum_sub_distrib, e₁, e₂, e₃]
  ring

noncomputable def castHomToAddMonoidHom : (Fin g → ℚ) →+ Fin g → ℂ := (Rat.castHom ℂ).toAddMonoidHom.compLeft _

def castRingHomToAddMonoidHom : (Fin g → ℤ) →+ Fin g → ℂ := (Int.castRingHom ℂ).toAddMonoidHom.compLeft _

theorem dotProductSumEq (u : Fin g → ℚ) (i) : castHomToAddMonoidHom u i = u i := rfl

theorem dotProductSumEq_2 (u : Fin g → ℤ) (i) : castRingHomToAddMonoidHom u i = u i := rfl

theorem mulVecDotProductEq_28 (A : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℚ) :
    castHomToAddMonoidHom (A.map (↑) *ᵥ u) = A.map (↑) *ᵥ castHomToAddMonoidHom u := by
  funext i
  simp [dotProductSumEq, mulVec, dotProduct]

theorem mulVecDotProductEq_32 (A : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℤ) :
    castRingHomToAddMonoidHom (A *ᵥ u) = A.map (↑) *ᵥ castRingHomToAddMonoidHom u := by
  funext i
  simp [dotProductSumEq_2, mulVec, dotProduct]

theorem cardEqIntermediateField (h : subringMvPolynomial Ω) {r m : ℕ} (hr : r ≠ 0) (S : Fin m → Matrix (Fin g) (Fin g) ℤ)
    (hS : ∑ i, S i * S i = (2 * r : ℤ) • 1)
    (mvPolynomialNeAeval : ∀ i, Ω * (S i).map (↑) = (S i)ᵀ.map (↑) * Ω) (a : Fin m → ZmultiplesCarrier (Fin g)) (τ : ZmultiplesCarrier (Fin g))
    (hτ : r • τ = ∑ i, submoduleInProof_2 (S i) (a i)) :
    r ^ Fintype.card (Fin g) * ∏ i, intermediateFieldInProof Ω (existsEncArr (a i - submoduleInProof_2 (S i) τ)) =
      ∑ b : toLexInProof (Fin g) r, ex (subIsSymm (natDegreeEqEval b) (r • τ) : ℚ) * ∏ i, intermediateFieldInProof Ω (existsEncArr (a i + submoduleInProof_2 (S i) (natDegreeEqEval b))) := by
  have := NeZero.mk hr
  have tendstoGtAtTop : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  let A : Fin m → Matrix (Fin g) (Fin g) ℂ := fun i => (S i).map (↑)
  have RelativeInequalityAt : ∀ i, (S i)ᵀ.map (↑) = (A i)ᵀ := fun _ => rfl
  have sAImpl : ∑ i, A i * A i = (2 * r : ℂ) • 1 := by
    have := congrArg (Int.castRingHom ℂ).mapMatrix hS
    rw [map_sum, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ] at this
    simp only [map_mul] at this
    exact_mod_cast this
  have s₁ : ∀ v, ∑ i, A i *ᵥ A i *ᵥ v = (2 * r : ℂ) • v := fun v => by
    simp only [mulVec_mulVec]
    rw [← sum_mulVec, sAImpl, smul_mulVec, one_mulVec]
  have s₂ : ∀ v, ∑ i, (A i)ᵀ *ᵥ (A i)ᵀ *ᵥ v = (2 * r : ℂ) • v := fun v => by
    simp only [mulVec_mulVec, ← transpose_mul]
    rw [← sum_mulVec, ← transpose_sum, sAImpl, transpose_smul, transpose_one, smul_mulVec, one_mulVec]
  have s₃ : ∀ v, ∑ i, S i *ᵥ S i *ᵥ v = (2 * r : ℤ) • v := fun v => by
    simp only [mulVec_mulVec]
    rw [← sum_mulVec, hS, smul_mulVec, one_mulVec]
  have supportIdentity : ∀ {u y x : Fin m → Fin g → ℂ} {μ η ξ : Fin g → ℂ}, (r : ℂ) • μ = ∑ i, A i *ᵥ u i →
      (r : ℂ) • η = ∑ i, (A i)ᵀ *ᵥ y i → (r : ℂ) • ξ = ∑ i, A i *ᵥ x i →
      ∑ i, OfNatLtEdivEqZeroOfLtTheory.matrixGtEval Ω (u i - A i *ᵥ μ) (y i - (A i)ᵀ *ᵥ η) (x i - A i *ᵥ ξ) =
        ∑ i, OfNatLtEdivEqZeroOfLtTheory.matrixGtEval Ω (u i) (y i) (x i) := fun hu hy hx => by
    have o₁ := sumIdentity_840 Ω A A (fun i u v => by
      rw [dotProductMulVecVecMulTransposeEq_4, mulVec_mulVec, mulVec_mulVec, mvPolynomialNeAeval]; rfl) s₁ hu hu
    have o := fun {u μ} hu => sumIdentity_840 1 A (fun i => (A i)ᵀ) (fun i u v => by
      rw [dotProductMulVecVecMulTransposeEq_4, one_mulVec, one_mulVec]) s₂ (u := u) (μ := μ) hu hy
    simp only [one_mulVec] at o
    simp only [OfNatLtEdivEqZeroOfLtTheory.matrixGtEval, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, o₁,
      o hu, o hx]
  let x : Fin m → Fin g → ℂ := fun i => castHomToAddMonoidHom (a i).1
  let y : Fin m → Fin g → ℂ := fun i => castHomToAddMonoidHom (a i).2
  have hx : (r : ℂ) • castHomToAddMonoidHom τ.1 = ∑ i, A i *ᵥ x i := by
    have := congrArg (fun z => castHomToAddMonoidHom z.1) hτ
    simpa only [Prod.smul_fst, Prod.fst_sum, map_nsmul, map_sum, submoduleInProof_2, mulVecDotProductEq_28,
      ← Nat.cast_smul_eq_nsmul ℂ] using this
  have hy : (r : ℂ) • castHomToAddMonoidHom τ.2 = ∑ i, (A i)ᵀ *ᵥ y i := by
    have := congrArg (fun z => castHomToAddMonoidHom z.2) hτ
    simp only [Prod.smul_snd, Prod.snd_sum, map_nsmul, map_sum, submoduleInProof_2, mulVecDotProductEq_28,
      ← Nat.cast_smul_eq_nsmul ℂ] at this
    exact this
  let G : (Fin m → Fin g → ℂ) → ℂ := fun d => ex (∑ i, OfNatLtEdivEqZeroOfLtTheory.matrixGtEval Ω (d i + x i) (y i) (x i))
  let W : (Fin m → Fin g → ℤ) → Fin g → ℤ := fun L => ∑ i, S i *ᵥ L i
  have hW : ∀ L, castRingHomToAddMonoidHom (W L) = ∑ i, A i *ᵥ castRingHomToAddMonoidHom (L i) := fun L => by
    simp only [W, map_sum, mulVecDotProductEq_32, A]
  have pt : ∀ a : Fin m → ZmultiplesCarrier (Fin g), HasSum (fun L : Fin m → Fin g → ℤ =>
      ex (∑ i, OfNatLtEdivEqZeroOfLtTheory.matrixGtEval Ω (castRingHomToAddMonoidHom (L i) + castHomToAddMonoidHom (a i).1) (castHomToAddMonoidHom (a i).2) (castHomToAddMonoidHom (a i).1)))
      (∏ i, intermediateFieldInProof Ω (existsEncArr (a i))) := OfNatLtEdivEqZeroOfLtTheory.intermediateFieldGt_3 h
  have lhs : HasSum (fun L : Fin m → Fin g → ℤ =>
      G fun i => castRingHomToAddMonoidHom (L i) - A i *ᵥ (r : ℂ)⁻¹ • castRingHomToAddMonoidHom (W L))
      (∏ i, intermediateFieldInProof Ω (existsEncArr (a i - submoduleInProof_2 (S i) τ))) := by
    refine (pt fun i => a i - submoduleInProof_2 (S i) τ).congr_fun fun L => congrArg ex ?_
    rw [← supportIdentity (μ := castHomToAddMonoidHom τ.1 - (r : ℂ)⁻¹ • castRingHomToAddMonoidHom (W L)) ?_ hy hx]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Prod.fst_sub, Prod.snd_sub, map_sub, submoduleInProof_2, mulVecDotProductEq_28, mulVec_sub]
      congr 1
      simp only [x, A]
      abel
    · simp only [mulVec_add, mulVec_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, s₁, ← hx,
        ← hW, smul_sub, smul_smul]
      rw [mul_inv_cancel₀ tendstoGtAtTop, mul_assoc, mul_inv_cancel₀ tendstoGtAtTop]
      module
  let β : (Fin g → Fin r) → Fin g → ℂ := fun b j => (b j : ℕ) / r
  have rhs : ∀ b : toLexInProof (Fin g) r, HasSum (fun K : Fin m → Fin g → ℤ =>
      ex (∑ j, 2 * ((W K j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ)) *
        G fun i => castRingHomToAddMonoidHom (K i) + A i *ᵥ β b.1)
      (ex (subIsSymm (natDegreeEqEval b) (r • τ) : ℚ) * ∏ i, intermediateFieldInProof Ω (existsEncArr (a i + submoduleInProof_2 (S i) (natDegreeEqEval b)))) := fun b => by
    refine ((pt fun i => a i + submoduleInProof_2 (S i) (natDegreeEqEval b)).mul_left _).congr_fun fun K => ?_
    rw [← addEqMul_2, ← addEqMul_2]
    congr 1
    have b₁ : castHomToAddMonoidHom (natDegreeEqEval b).1 = β b.1 := funext fun j => by simp [dotProductSumEq, natDegreeEqEval, β]
    have b₂ : castHomToAddMonoidHom (natDegreeEqEval b).2 = β b.2 := funext fun j => by simp [dotProductSumEq, natDegreeEqEval, β]
    have c₁ : ∑ j, 2 * ((W K j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ) =
        2 * (castRingHomToAddMonoidHom (W K) ⬝ᵥ β b.2 + r * β b.1 ⬝ᵥ β b.2) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, β, dotProductSumEq_2]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      field_simp
    have c₂ : ((subIsSymm (natDegreeEqEval b) (r • τ) : ℚ) : ℂ) =
        r * β b.1 ⬝ᵥ castHomToAddMonoidHom τ.2 - r * castHomToAddMonoidHom τ.1 ⬝ᵥ β b.2 := by
      rw [← b₁, ← b₂]
      simp only [subIsSymm, dotProduct, Finset.mul_sum, dotProductSumEq, Prod.smul_fst, Prod.smul_snd,
        Pi.smul_apply]
      simp only [nsmul_eq_mul]
      push_cast
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
    have e₁ : ∑ i, x i ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = r * castHomToAddMonoidHom τ.1 ⬝ᵥ β b.2 := by
      simp only [← dotProductMulVecVecMulTransposeEq_4]
      rw [← sum_dotProduct, ← hx, smul_dotProduct, smul_eq_mul]
    have e₂ : ∑ i, A i *ᵥ β b.1 ⬝ᵥ y i = r * β b.1 ⬝ᵥ castHomToAddMonoidHom τ.2 := by
      simp only [dotProductMulVecVecMulTransposeEq_4]
      rw [← dotProduct_sum, ← hy, dotProduct_smul, smul_eq_mul]
    have e₃ : ∑ i, A i *ᵥ β b.1 ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = 2 * r * β b.1 ⬝ᵥ β b.2 := by
      simp only [dotProductMulVecVecMulTransposeEq_4]
      rw [← dotProduct_sum, s₂, dotProduct_smul, smul_eq_mul]
    have e₄ : ∑ i, castRingHomToAddMonoidHom (K i) ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = castRingHomToAddMonoidHom (W K) ⬝ᵥ β b.2 := by
      simp only [← dotProductMulVecVecMulTransposeEq_4]
      rw [← sum_dotProduct, ← hW]
    simp only [Prod.fst_add, Prod.snd_add, map_add, submoduleInProof_2, mulVecDotProductEq_28, b₁, b₂, c₁, c₂, RelativeInequalityAt]
    change _ = _ + ∑ i, OfNatLtEdivEqZeroOfLtTheory.matrixGtEval Ω (castRingHomToAddMonoidHom (K i) + (x i + A i *ᵥ β b.1)) (y i + (A i)ᵀ *ᵥ β b.2)
      (x i + A i *ᵥ β b.1)
    simp only [show ∀ i, castRingHomToAddMonoidHom (K i) + (x i + A i *ᵥ β b.1) = castRingHomToAddMonoidHom (K i) + A i *ᵥ β b.1 + x i from
      fun i => by abel, OfNatLtEdivEqZeroOfLtTheory.matrixGtEval, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    generalize (∑ i : Fin m, (_ : Fin g → ℂ) ⬝ᵥ Ω *ᵥ _) = q
    simp only [add_dotProduct, dotProduct_add, ← Finset.mul_sum, Finset.sum_add_distrib,
      e₁, e₂, e₃, e₄]
    ring
  let w : (Fin m → Fin g → ℤ) → Fin g → Fin r := fun L j =>
    ⟨((-W L j) % r).toNat, by
      have := Int.emod_lt_of_pos (-W L j) (Int.natCast_pos.2 (Nat.pos_of_ne_zero hr))
      omega⟩
  have hw : ∀ L j, ((w L j : ℕ) : ℤ) = (-W L j) % r := fun L j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hr))
  have Wa : ∀ L v j, W (fun i => L i + S i *ᵥ v) j = W L j + 2 * r * v j := fun L v j => by
    simp only [W, mulVec_add, Finset.sum_add_distrib, s₃]
    rfl
  let J : (Fin m → Fin g → ℤ) → (Fin g → Fin r) × (Fin m → Fin g → ℤ) := fun L =>
    (w L, fun i => L i + S i *ᵥ fun j => (-W L j) / r)
  have hInrIdentity_4 : ∀ L j, W (J L).2 j + (J L).1 j = r * ((-W L j) / r) := fun L j => by
    simp only [J, hw, Wa]
    linear_combination Int.emod_add_mul_ediv (-W L j) r
  have inj : Function.Injective J := fun L L' e => funext fun i => by
    have a : (fun j => (-W L j) / r) = fun j => (-W L' j) / r := funext fun j => by
      have a := hInrIdentity_4 L j
      rw [e, hInrIdentity_4, mul_right_inj' (Int.natCast_ne_zero.2 hr)] at a
      exact a.symm
    have := congrFun (congrArg Prod.snd e) i
    simp only [J, a] at this
    exact add_right_cancel this
  let F : (Fin g → Fin r) × (Fin m → Fin g → ℤ) → ℂ := fun t => ∑ b : Fin g → Fin r,
    ex (∑ j, 2 * ((W t.2 j + t.1 j : ℤ) : ℂ) / r * (b j : ℕ)) *
      G fun i => castRingHomToAddMonoidHom (t.2 i) + A i *ᵥ β t.1
  have tot : HasSum F (r ^ Fintype.card (Fin g) * ∏ i, intermediateFieldInProof Ω (existsEncArr (a i - submoduleInProof_2 (S i) τ))) := by
    refine (inj.hasSum_iff fun t ht => ?_).1 ?_
    · simp only [F, ← Finset.sum_mul, OfNatLtEdivEqZeroOfLtTheory.submonoidDep hr]
      rw [if_neg fun H => ht ?_, zero_mul]
      choose u hu using H
      have s : ∀ j, -W (fun i => t.2 i + S i *ᵥ (-u)) j = t.1 j + r * u j := fun j => by
        rw [Wa, Pi.neg_apply]
        linear_combination -hu j
      have lt : ∀ j, ((t.1 j : ℕ) : ℤ) < r := fun j => Int.ofNat_lt.2 (t.1 j).2
      refine ⟨fun i => t.2 i + S i *ᵥ (-u),
        Prod.ext (funext fun j => Fin.ext (Nat.cast_injective (R := ℤ) ?_)) (funext fun i => ?_)⟩
      · refine (hw _ j).trans ?_
        rw [s, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (lt j)]
      · have : (fun j => -W (fun i => t.2 i + S i *ᵥ (-u)) j / r) = u := funext fun j => by
          rw [s, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 hr),
            Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (lt j), zero_add]
        simp only [J, this]
        rw [mulVec_neg, neg_add_cancel_right]
    · refine (lhs.mul_left _).congr_fun fun L => ?_
      simp only [Function.comp_apply, F, ← Finset.sum_mul, OfNatLtEdivEqZeroOfLtTheory.submonoidDep hr]
      rw [if_pos fun j => ⟨_, hInrIdentity_4 L j⟩]
      congr 2
      funext i
      simp only [J, map_add, mulVecDotProductEq_32]
      rw [add_assoc, ← mulVec_add, sub_eq_add_neg, ← mulVec_neg]
      congr 2
      funext j
      have := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv (-W L j) r)
      rw [← hw] at this
      simp only [β, dotProductSumEq_2, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast at this ⊢
      field_simp
      linear_combination this
  rw [Fintype.sum_prod_type]
  exact (tot.prod_fiberwise fun b₁ => hasSum_sum fun b₂ _ => rhs (b₁, b₂)).unique
    (hasSum_fintype _)

theorem submoduleEqA_2 (a : ZmultiplesCarrier (Fin g)) : submoduleInProof_2 1 a = a := by
  simp [submoduleInProof_2]

end ComplexTori.T

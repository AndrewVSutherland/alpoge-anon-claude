import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelModularVarieties.SiegelSpaceAction.SymFromRows
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.LieSubmoduleSubmoduleCondition_5
open Matrix Complex SiegelModularVarieties
open scoped Kronecker ComplexOrder
variable {g G : ℕ}

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {U : Submodule ℂ V} {x : V}
theorem mulMemOfReal (h : x + x ∈ U) : x ∈ U := (U.smul_mem_iff two_ne_zero).1 ((two_smul ℂ x).symm ▸ h)
theorem addGtLam_2 (h : x + x = 0) : x = 0 := mulMemOfReal (U := ⊥) h
theorem xMemU [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] V) (hf : ∀ y, f y = 0 → y = 0) (hU : ∀ y ∈ U, f y ∈ U) (h : f x ∈ U) :
    x ∈ U := by
  have i := (injective_iff_map_eq_zero f).2 hf
  obtain ⟨y, e⟩ := LinearMap.surjective_of_injective (f := f.restrict hU) (fun a b e => Subtype.ext (i (congrArg Subtype.val e))) ⟨_, h⟩
  exact i (congrArg Subtype.val e) ▸ y.2
end
section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem mulEqAdd_131 {u v : Matrix n n ℂ} (h : u * v = 1 + 1) : v * u = 1 + 1 := by
  have := mul_eq_one_comm.1 (show ((2 : ℂ)⁻¹ • u) * v = 1 by rw [smul_mul_assoc, h, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero])
  rwa [mul_smul_comm, inv_smul_eq_iff₀ two_ne_zero, two_smul] at this
theorem rankBoundElimIdentity {a h : Matrix n n ℂ} {b k : Matrix m m ℂ} {ζ : Matrix m n ℂ} (h1 : h.PosDef) (h2 : (a * h).PosDef) (k1Impl : k.PosDef)
    (k2Impl : (b * k).PosDef) (e : ζ * a + b * ζ = 0) : ζ = 0 := by
  obtain ⟨ζ, rfl⟩ : ∃ y, ζ = k * y := ⟨_, (mul_nonsing_inv_cancel_left _ _ k1Impl.det_pos.ne'.isUnit).symm⟩
  have := mulVec_injective_iff_isUnit.2 ((h2.transpose.kronecker k1Impl).add (h1.transpose.kronecker k2Impl)).isUnit
    (a₁ := ζ.vec) (a₂ := 0) (by
      rw [add_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec, transpose_transpose, transpose_transpose, ← vec_add,
        ← Matrix.mul_assoc, Matrix.mul_assoc b, ← Matrix.add_mul, e, Matrix.zero_mul, mulVec_zero, vec_zero])
  rw [vec_eq_zero_iff.1 this, Matrix.mul_zero]
theorem valueEqZero_706 {E : Matrix m n ℂ} {X ζ : Matrix m m ℂ} {c h : Matrix n n ℂ} (h1 : h.PosDef)
    (h2 : ((1 - c * (Eᵀ * X * E)) * h).PosDef) (h3 : ((1 - Eᵀ * X * E * c) * h).PosDef)
    (e : ζ * (1 - E * c * Eᵀ * X) + (1 - X * (E * c * Eᵀ)) * ζ = 0) : ζ = 0 := by
  have o : ((1 : Matrix m m ℂ) * 1).PosDef := (mul_one (1 : Matrix m m ℂ)).symm ▸ PosDef.one
  have a : Eᵀ * (ζ * E) = 0 := rankBoundElimIdentity h1 h2 h1 h3 (by
    simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using congrArg (Eᵀ * · * E) e)
  have b : ζ * E = 0 := rankBoundElimIdentity h1 h2 .one o (by
    simpa [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, a] using congrArg (· * E) e)
  rw [mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b] at e
  have d : Eᵀ * ζ = 0 := rankBoundElimIdentity .one o h1 h3 (by
    simpa [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using congrArg (Eᵀ * ·) e)
  exact addGtLam_2 (by simpa [sub_mul, Matrix.mul_assoc, d] using e)
end

abbrev submoduleField : matrixSymplecticGroup G ℂ := fromBlocks 1 0 0 (-1)
def lo (G : ℕ) : Pt G →ₗ[ℂ] matrixSymplecticGroup G ℂ := ⟨⟨fun X => fromBlocks 0 0 X 0, by simp [fromBlocks_add]⟩, by simp [fromBlocks_smul]⟩
section
variable {W : Submodule ℂ (matrixSymplecticGroup G ℂ)} (colIdentity : ∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) (finrankEqProd : ∀ A ∈ W, submoduleField * A - A * submoduleField ∈ W)
  {a b c d X C : Pt G}
include finrankEqProd
theorem evalEqUniv_2 (h : fromBlocks a b c d ∈ W) : lo G c ∈ W ∧ fromBlocks 0 b 0 0 ∈ W := by
  have s : ∀ {a b c d : Pt G}, fromBlocks a b c d ∈ W → fromBlocks 0 b (-c) 0 ∈ W := fun h => mulMemOfReal (by
    simpa [fromBlocks_multiply, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using finrankEqProd _ h)
  exact ⟨mulMemOfReal (by simpa [lo, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using sub_mem (s (s h)) (s h)),
    mulMemOfReal (by simpa [fromBlocks_add] using add_mem (s (s h)) (s h))⟩
include colIdentity
theorem fromBlocksMemW (h : fromBlocks a b c d ∈ W) (hX : lo G X ∈ W) : fromBlocks (b * X) 0 (d * X - X * a) (-(X * b)) ∈ W := by
  simpa [lo, fromBlocks_multiply, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using colIdentity _ h _ hX
theorem move (h : fromBlocks a b c d ∈ W) (hX : lo G X ∈ W) : lo G (c + d * X - X * (a + b * X)) ∈ W := by
  have u := fromBlocksMemW colIdentity finrankEqProd h hX
  have v := add_mem (evalEqUniv_2 finrankEqProd h).1 (evalEqUniv_2 finrankEqProd u).1
  refine mulMemOfReal (Eq.subst (motive := (· ∈ W)) ?_ (add_mem (add_mem v v) (evalEqUniv_2 finrankEqProd (fromBlocksMemW colIdentity finrankEqProd u hX)).1))
  simp only [← map_add]
  congr 1; noncomm_ring
theorem submoduleFieldIff {H : matrixSymplecticGroup G ℂ} (e : H * fromBlocks 1 C X 1 = fromBlocks 1 C X 1 * submoduleField)
    (subIsSymm : ∀ ζ, ζ * (1 - C * X) + (1 - X * C) * ζ = 0 → ζ = 0) (up : lo G X ∈ W → fromBlocks 0 C 0 0 ∈ W) :
    H - submoduleField ∈ W ↔ lo G X ∈ W := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, H = fromBlocks a b c d := ⟨_, _, _, _, (fromBlocks_toBlocks H).symm⟩
  have e' := e
  simp only [fromBlocks_multiply, fromBlocks_inj, mul_one, mul_zero, add_zero, zero_add, mul_neg] at e'
  obtain ⟨e1, e2, e3Impl, e4⟩ := e'
  have u : (a + 1) * (1 - C * X) = 1 + 1 := by linear_combination (norm := noncomm_ring) e1 - e2 * X
  have v : (1 - d) * (1 - X * C) = 1 + 1 := by linear_combination (norm := noncomm_ring) e3Impl * C - e4
  have u' := mulEqAdd_131 u
  have v' := mulEqAdd_131 v
  refine ⟨fun h => ?_, fun h => ?_⟩
  · replace h : fromBlocks (a - 1) b c (d + 1) ∈ W := by simpa [fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using h
    refine xMemU (U := W.comap (lo G)) (LinearMap.mulLeft ℂ (1 - d) + LinearMap.mulRight ℂ (a + 1)) (fun y z => subIsSymm y (addGtLam_2 ?_))
      (fun y z => ?_) ?_
    · replace z : (1 - d) * y + y * (a + 1) = 0 := z
      linear_combination (norm := noncomm_ring) (1 - X * C) * z * (1 - C * X) - v' * y * (1 - C * X) - (1 - X * C) * y * u
    · have := sub_mem (add_mem (add_mem z z) (add_mem z z)) (show _ ∈ W.comap (lo G) from (evalEqUniv_2 finrankEqProd (fromBlocksMemW colIdentity finrankEqProd h z)).1)
      exact Set.mem_of_eq_of_mem (s := W.comap (lo G)) (show (1 - d) * y + y * (a + 1) = _ by noncomm_ring) this
    · have : c ∈ W.comap (lo G) := (evalEqUniv_2 finrankEqProd h).1
      refine Set.mem_of_eq_of_mem (s := W.comap (lo G)) (show (1 - d) * X + X * (a + 1) = _ from sub_eq_zero.1 (addGtLam_2 ?_))
        (add_mem this this)
      linear_combination (norm := noncomm_ring) (1 - d) * X * u' - v * X * (a + 1) - e3Impl - e3Impl - e3Impl - e3Impl
  · obtain ⟨Y, hY⟩ : ∃ Y : matrixSymplecticGroup G ℂ, Y = fromBlocks 0 C X 0 := ⟨_, rfl⟩
    have y0Impl : Y ∈ W := by simpa [hY, lo, fromBlocks_add] using add_mem h (up h)
    have y1Impl : Y * submoduleField = -(submoduleField * Y) := by simp [hY, fromBlocks_multiply, fromBlocks_neg]
    have y2 : (1 - Y * Y) * fromBlocks (a + 1) 0 0 (1 - d) = 1 + 1 := by
      rw [hY, ← fromBlocks_one, sub_eq_add_neg]
      simp [fromBlocks_multiply, fromBlocks_add, fromBlocks_neg, ← sub_eq_add_neg, u', v', -fromBlocks_one]
    rw [show fromBlocks 1 C X 1 = 1 + Y by rw [hY, ← fromBlocks_one, fromBlocks_add]; simp] at e
    generalize fromBlocks a b c d = H, fromBlocks (a + 1) 0 0 (1 - d) = R at *
    refine (xMemU (U := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Y + LinearMap.mulRight ℂ Y)) (LinearMap.mulRight ℂ (1 + Y))
      (fun y (z : y * (1 + Y) = 0) => addGtLam_2 ?_) (fun y ⟨z, (w : Y * y + y * Y = 0)⟩ => ⟨mulMemOfReal ?_, ?_⟩) ⟨?_, ?_⟩).1
    · linear_combination (norm := noncomm_ring) z * (1 - Y) * R - y * y2
    · exact Set.mem_of_eq_of_mem (s := W) (show y * (1 + Y) + y * (1 + Y) = _ by linear_combination (norm := noncomm_ring) w)
        (add_mem (add_mem z z) (colIdentity _ z _ y0Impl))
    · show Y * (y * (1 + Y)) + y * (1 + Y) * Y = 0
      linear_combination (norm := noncomm_ring) w * (1 + Y)
    · exact Set.mem_of_eq_of_mem (s := W) (show (H - submoduleField) * (1 + Y) = _ by linear_combination (norm := noncomm_ring) e)
        (neg_mem (finrankEqProd _ y0Impl))
    · show Y * ((H - submoduleField) * (1 + Y)) + (H - submoduleField) * (1 + Y) * Y = 0
      linear_combination (norm := noncomm_ring) Y * e + e * Y + Y * y1Impl - y1Impl * Y
end

abbrev comapIffValuation_2 {n : Type} [Fintype n] [DecidableEq n] : Matrix n n ℂ →+* Matrix n n ℂ := (starRingEnd ℂ).mapMatrix
theorem aIdentity_108 (A : Pt G) : comapIffValuation_2 (comapIffValuation_2 A) = A := by ext; simp
theorem fromBlocksIdentity_36 (a b c d : Pt G) : comapIffValuation_2 (fromBlocks a b c d) = fromBlocks (comapIffValuation_2 a) (comapIffValuation_2 b) (comapIffValuation_2 c) (comapIffValuation_2 d) := fromBlocks_map _ _ _ _ _
def finrankIdentity (e T : Pt G) : matrixSymplecticGroup G ℂ := fromBlocks T (comapIffValuation_2 T * e + (1 - e)) 1 e
def ev (T : Pt G) : matrixSymplecticGroup G ℂ →ₗ[ℂ] Pt G :=
  ⟨⟨fun A => matrixInProof_36 T * A * matrixInProof_37 T, by simp [Matrix.mul_add, Matrix.add_mul]⟩, by simp⟩
def cjImpl (F : matrixSymplecticGroup G ℂ) : matrixSymplecticGroup G ℂ →ₗ[ℂ] matrixSymplecticGroup G ℂ := LinearMap.mulRight ℂ F⁻¹ ∘ₗ LinearMap.mulLeft ℂ F
theorem ofRealIdentity_8 {F A B : matrixSymplecticGroup G ℂ} (u : IsUnit F.det) (h : B * F = F * A) : cjImpl F A = B :=
  (congrArg (· * F⁻¹) h.symm).trans (mul_nonsing_inv_cancel_right _ _ u)
theorem mulIdentity_51 {F : matrixSymplecticGroup G ℂ} (u : IsUnit F.det) (A : matrixSymplecticGroup G ℂ) : cjImpl F A * F = F * A := nonsing_inv_mul_cancel_right _ _ u
theorem mulIdentity_642 {F : matrixSymplecticGroup G ℂ} (u : IsUnit F.det) (A B : matrixSymplecticGroup G ℂ) : cjImpl F (A * B - B * A) = cjImpl F A * cjImpl F B - cjImpl F B * cjImpl F A :=
  ofRealIdentity_8 u (by simp only [sub_mul, mul_sub, mul_assoc, mulIdentity_51 u]; simp only [← mul_assoc, mulIdentity_51 u])
theorem fromBlocksEqB {F : matrixSymplecticGroup G ℂ} (u : IsUnit F.det) (B : matrixSymplecticGroup G ℂ) : ∃ a b c d, cjImpl F (fromBlocks a b c d) = B :=
  ⟨_, _, _, _, (congrArg _ (fromBlocks_toBlocks (F⁻¹ * (B * F)))).trans (ofRealIdentity_8 u (mul_nonsing_inv_cancel_left _ _ u).symm)⟩
section
variable {e T T' X : Pt G} (u : IsUnit (finrankIdentity e T).det) (rel : (T' - T) * (1 + e * X) = (1 - e - (T - comapIffValuation_2 T) * e) * X)
include u rel
omit u in
theorem matrixEqFinrankIdentity : matrixInProof_37 T' * (1 + e * X) = finrankIdentity e T * fromRows (1 : Pt G) X := by
  rw [matrixInProof_37, finrankIdentity, fromRows_mul, fromBlocks_mul_fromRows, mul_one, one_mul, one_mul]
  congr 1; linear_combination (norm := noncomm_ring) rel
theorem evalIdentity_146 (a b c d : Pt G) : ev T' (cjImpl (finrankIdentity e T) (fromBlocks a b c d)) * (1 + e * X) =
    (1 - e - (T' - comapIffValuation_2 T) * e) * (c + d * X - X * (a + b * X)) := by
  change matrixInProof_36 T' * cjImpl (finrankIdentity e T) (fromBlocks a b c d) * matrixInProof_37 T' * (1 + e * X) = _
  rw [Matrix.mul_assoc, matrixEqFinrankIdentity rel, Matrix.mul_assoc, ← Matrix.mul_assoc _ (finrankIdentity e T), mulIdentity_51 u, Matrix.mul_assoc, fromBlocks_mul_fromRows,
    finrankIdentity, fromBlocks_mul_fromRows, matrixInProof_36, fromCols_mul_fromRows]
  linear_combination (norm := noncomm_ring) -rel * (a + b * X)
variable {W : Submodule ℂ (matrixSymplecticGroup G ℂ)} (colIdentity : ∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) {H H' : matrixSymplecticGroup G ℂ}
  (hH : H * finrankIdentity e T = finrankIdentity e T * submoduleField) (finrankEqProd : ∀ A ∈ W, H * A - A * H ∈ W)
include colIdentity hH finrankEqProd
theorem iffMinpolyRootSet (hX : cjImpl (finrankIdentity e T) (lo G X) ∈ W) (k : IsUnit (1 + e * X)) (Z : Pt G) : Z ∈ W.map (ev T') ↔
    ∃ ζ, cjImpl (finrankIdentity e T) (lo G ζ) ∈ W ∧ Z * (1 + e * X) = (1 - e - (T' - comapIffValuation_2 T) * e) * ζ := by
  refine ⟨?_, fun ⟨ζ, a, b⟩ => ⟨_, a, k.mul_left_injective ((evalIdentity_146 u rel 0 0 ζ 0).trans (by simpa using b.symm))⟩⟩
  rintro ⟨A, hA, rfl⟩
  obtain ⟨a, b, c, d, rfl⟩ := fromBlocksEqB u A
  exact ⟨_, move (W := W.comap (cjImpl _)) (fun A p B q => Set.mem_of_eq_of_mem (s := W) (mulIdentity_642 u A B) (colIdentity _ p _ q))
    (fun A p => Set.mem_of_eq_of_mem (s := W) (mulIdentity_642 u _ A) ((ofRealIdentity_8 u hH).symm ▸ finrankEqProd _ p)) hA hX, evalIdentity_146 u rel a b c d⟩
theorem natDegreeNeEval (eeImpl : e * e = e) (ce : comapIffValuation_2 e = e) (cW : ∀ A ∈ W, comapIffValuation_2 A ∈ W) (hHImpl : H' * finrankIdentity e T' = finrankIdentity e T' * submoduleField)
    (subIsSymm : ∀ ζ, ζ * (1 - e * comapIffValuation_2 X * e * X) + (1 - X * (e * comapIffValuation_2 X * e)) * ζ = 0 → ζ = 0) :
    H' - H ∈ W ↔ cjImpl (finrankIdentity e T) (lo G X) ∈ W := by
  have r := congrArg comapIffValuation_2 rel
  simp only [map_mul, map_sub, map_add, map_one, ce, aIdentity_108] at r
  have f : finrankIdentity e T * fromBlocks 1 (e * comapIffValuation_2 X * e) X 1 =
      finrankIdentity e T' * fromBlocks (1 + e * X) 0 0 (1 + e * comapIffValuation_2 X * e - (1 - e) * comapIffValuation_2 X * e) := by
    simp only [finrankIdentity, fromBlocks_multiply, fromBlocks_inj]
    exact ⟨by linear_combination (norm := noncomm_ring) -rel,
      by linear_combination (norm := noncomm_ring) -r * e + (1 - comapIffValuation_2 T') * eeImpl * comapIffValuation_2 X * e + (1 - comapIffValuation_2 T') * eeImpl * comapIffValuation_2 X * e,
      by noncomm_ring, by linear_combination (norm := noncomm_ring) -eeImpl * comapIffValuation_2 X * e - eeImpl * comapIffValuation_2 X * e⟩
  have i := ((isUnit_iff_isUnit_det _).2 u).mul_right_injective
  have n' : ∀ A ∈ W.comap (cjImpl (finrankIdentity e T)), submoduleField * A - A * submoduleField ∈ W.comap (cjImpl (finrankIdentity e T)) :=
    fun A p => Set.mem_of_eq_of_mem (s := W) (mulIdentity_642 u _ A) ((ofRealIdentity_8 u hH).symm ▸ finrankEqProd _ p)
  obtain ⟨a, b, c, d, rfl⟩ := fromBlocksEqB u H'
  rw [← ofRealIdentity_8 u hH, ← map_sub]
  refine submoduleFieldIff (W := W.comap (cjImpl _)) (fun A p B q => Set.mem_of_eq_of_mem (s := W) (mulIdentity_642 u A B) (colIdentity _ p _ q)) n' (i ?_) subIsSymm
    fun h => ?_
  · beta_reduce
    rw [← mul_assoc, ← mulIdentity_51 u, mul_assoc, f, ← mul_assoc, hHImpl, ← mul_assoc, f, mul_assoc (finrankIdentity e T'), mul_assoc (finrankIdentity e T')]
    simp [fromBlocks_multiply]
  · obtain ⟨p, q, s, t, w⟩ := fromBlocksEqB u (comapIffValuation_2 (cjImpl (finrankIdentity e T) (lo G X)))
    have z : fromBlocks p q s t * fromBlocks 0 0 0 1 = fromBlocks 0 (e * comapIffValuation_2 X * e) 0 ((1 - e) * comapIffValuation_2 X * e) := i (by
      have : finrankIdentity e T * fromBlocks 0 0 0 1 = comapIffValuation_2 (finrankIdentity e T) * fromBlocks 0 e 0 (1 - e) := by
        simp only [finrankIdentity, fromBlocksIdentity_36, fromBlocks_multiply, fromBlocks_inj, map_mul, map_sub, map_add, map_one, ce, aIdentity_108]
        exact ⟨by simp, by linear_combination (norm := noncomm_ring) (T - 1) * eeImpl, by simp,
          by linear_combination (norm := noncomm_ring) eeImpl⟩
      beta_reduce
      rw [← mul_assoc, ← mulIdentity_51 u, w, mul_assoc, this, ← mul_assoc, ← map_mul, mulIdentity_51 u]
      simp only [finrankIdentity, lo, LinearMap.coe_mk, AddHom.coe_mk, fromBlocksIdentity_36, fromBlocks_multiply, fromBlocks_inj, map_mul, map_sub, map_add,
        map_one, map_zero, ce, aIdentity_108]
      exact ⟨by simp, by linear_combination (norm := noncomm_ring) (comapIffValuation_2 T - 1) * eeImpl * comapIffValuation_2 X * e, by simp,
        by linear_combination (norm := noncomm_ring) eeImpl * comapIffValuation_2 X * e⟩)
    simp only [fromBlocks_multiply, fromBlocks_inj, mul_zero, zero_add, mul_one] at z
    exact z.2.1 ▸ (evalEqUniv_2 n' (show cjImpl _ (fromBlocks p q s t) ∈ W from w.symm ▸ cW _ h)).2
end

end OptimalSubvarieties.LieSubmoduleSubmoduleCondition_5

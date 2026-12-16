module

public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm

@[expose] public section

noncomputable section
namespace ArtinLSeries.WittLinearExtension
namespace PrimeMatrixCondition_7

open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime]

theorem linearIndependentEqCoeff {A σ : Type} [Fintype A] (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hw : OrthonormalCondition w) :
    ∃ (i : σ ↪ A) (v : A → A → PrimeFieldClosure p), LinearIndependent (PrimeFieldClosure p) v ∧ ∀ α l, v (i α) l = (w α l).coeff 0 := by
  let r : σ → A → PrimeFieldClosure p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (PrimeFieldClosure p) r := hw
  have hs : LinearIndepOn (PrimeFieldClosure p) id (Set.range r) := (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (PrimeFieldClosure p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) :=
    ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h => hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → PrimeFieldClosure p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl

theorem isUnitDet_11 {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (WittVectorSubfieldCarrier p)) (v : A → A → PrimeFieldClosure p)
    (hvImpl : LinearIndependent (PrimeFieldClosure p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have hmapImpl : (WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* PrimeFieldClosure p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have hdetImpl : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← hmapImpl, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [hdetImpl]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hvImpl)).ne_zero

theorem matrixEqOne_50 {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (WittVectorSubfieldCarrier p)) (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : WittVectorSubfieldCarrier p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (WittVectorSubfieldCarrier p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : WittVectorSubfieldCarrier p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0 (Matrix.of fun _ _ => (↑hu.unit⁻¹ : WittVectorSubfieldCarrier p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : WittVectorSubfieldCarrier p))]
  exact hu.mul_val_inv

end PrimeMatrixCondition_7

open PrimeMatrixCondition_7 in
theorem matrixWittVector_3 : PrimeMatrixCondition_7 := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, hvImpl, hvw⟩ := linearIndependentEqCoeff w hw
  let h : Matrix A A (WittVectorSubfieldCarrier p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have mulLeAdd : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [mulLeAdd, hvw]
    · simp [h, hx]
  have hu := isUnitDet_11 h v hvImpl hres
  exact ⟨i, _, matrixEqOne_50 h hu, fun α => ⟨rfl, fun l => mulLeAdd α l⟩⟩

end ArtinLSeries.WittLinearExtension

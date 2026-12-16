module
public import P.FaltingsHeightBounds.GaussValuationResidues.SubalgebraEquivMapOfInjective
public import P.FaltingsHeightBounds.GaussValuationResidues.MeasurableEquivPiCongrLeft

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
namespace RelIndexCondition_3
open MeasureTheory
open scoped ENNReal NNReal

theorem sumIdentity_33 : ∀ (J : Type) [Fintype J] (α : J → Type) (h : ∀ j, α j → ℝ≥0∞),
    ∑' t : (∀ j, α j), ∏ j, h j (t j) = ∏ j, ∑' a, h j a := by
  refine Fintype.induction_empty_option ?_ ?_ ?_
  · intro J J' _ e ih α h
    letI : Fintype J := Fintype.ofEquiv J' e.symm
    rw [← (Equiv.piCongrLeft α e).tsum_eq]
    have key : ∀ t : (∀ j, α (e j)), ∏ j', h j' (Equiv.piCongrLeft α e t j') = ∏ j, h (e j) (t j) := by
      intro t
      rw [← Fintype.prod_equiv e (fun j => h (e j) (t j)) (fun j' => h j' (Equiv.piCongrLeft α e t j'))]
      intro j
      rw [Equiv.piCongrLeft_apply_apply]
    simp_rw [key]
    rw [ih (fun j => α (e j)) (fun j => h (e j))]
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  · intro α h
    simp only [Finset.univ_eq_empty, Finset.prod_empty, tsum_const, ENNReal.tsum_const]
    simp
  · intro J _ ih α h
    rw [← (Equiv.piOptionEquivProd (β := α)).symm.tsum_eq, ENNReal.tsum_prod']
    simp only [Fintype.prod_option, Equiv.piOptionEquivProd_symm_apply]
    simp_rw [ENNReal.tsum_mul_left, ih (fun j => α (some j)) (fun j => h (some j)), ENNReal.tsum_mul_right]

section
variable {J : Type} [Fintype J] {E : J → Type} [∀ j, Field (E j)] [∀ j, Algebra AlgebraicClosureCarrier (E j)] {F : Type} [Field F]
  [Algebra AlgebraicClosureCarrier F] (i : ∀ j, E j →ₐ[AlgebraicClosureCarrier] F) (R : ∀ j, Subalgebra AlgebraicClosureCarrier (E j))

abbrev subgroupSymplecticGroup : Subalgebra AlgebraicClosureCarrier F := Algebra.adjoin AlgebraicClosureCarrier (⋃ j, i j '' (R j : Set (E j)))

theorem subsetAdjoinMemIUnionMem (j : J) {r : E j} (hr : r ∈ R j) : i j r ∈ subgroupSymplecticGroup i R :=
  Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨j, r, hr, rfl⟩)

def inclusion (j : J) : R j →ₐ[AlgebraicClosureCarrier] subgroupSymplecticGroup i R :=
  ((i j).comp (R j).val).codRestrict _ fun r => subsetAdjoinMemIUnionMem i R j r.2

@[simp] theorem inclusionIdentity_3 (j : J) (r : R j) : (inclusion i R j r : F) = i j r := rfl

theorem univBiUnion_2 (hR : ∀ j, (R j).FG) : (subgroupSymplecticGroup i R).FG := by
  classical
  choose s hs using hR
  refine ⟨Finset.univ.biUnion fun j => (s j).image (i j), le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro y hy
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Finset.coe_image,
      Set.mem_iUnion, Set.mem_image, Finset.mem_coe] at hy
    obtain ⟨j, a, ha, rfl⟩ := hy
    exact subsetAdjoinMemIUnionMem i R j (hs j ▸ Algebra.subset_adjoin ha)
  · rw [Algebra.adjoin_le_iff]
    intro y hy
    obtain ⟨j, a, ha, rfl⟩ : ∃ j, ∃ a ∈ R j, i j a = y := by simpa using hy
    have h2 : i j a ∈ (Algebra.adjoin AlgebraicClosureCarrier (s j : Set (E j))).map (i j) := ⟨a, (hs j).symm ▸ ha, rfl⟩
    rw [AlgHom.map_adjoin] at h2
    refine Algebra.adjoin_mono ?_ h2
    intro b hb
    obtain ⟨c, hc, rfl⟩ := hb
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Finset.coe_image,
      Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
    exact ⟨j, c, hc, rfl⟩

theorem isFractionRingInProof_9 (hR : ∀ j, IsFractionRing (R j) (E j))
    (htop : IntermediateField.adjoin AlgebraicClosureCarrier (⋃ j, Set.range (i j)) = ⊤) : IsFractionRing (subgroupSymplecticGroup i R) F := by
  have key : ∀ z : F, ∃ r ∈ subgroupSymplecticGroup i R, ∃ s ∈ subgroupSymplecticGroup i R, z = r / s := by
    intro z
    refine IntermediateField.mem_adjoin_iff_div.1 ?_
    have hle : IntermediateField.adjoin AlgebraicClosureCarrier (⋃ j, Set.range (i j)) ≤
        IntermediateField.adjoin AlgebraicClosureCarrier (⋃ j, i j '' (R j : Set (E j))) := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      obtain ⟨j, e, rfl⟩ : ∃ j, ∃ e, i j e = y := by simpa using hy
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R j) e
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨j, a, a.2, rfl⟩))
        (IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨j, b, b.2, rfl⟩))
    exact hle (htop ▸ IntermediateField.mem_top)
  exact
    { map_units := fun ⟨y, hy⟩ => IsUnit.mk0 _ fun h => mem_nonZeroDivisors_iff_ne_zero.mp hy (Subtype.ext h)
      surj := fun z => by
        obtain ⟨r, hr, s, hs, rfl⟩ := key z
        by_cases h0 : s = 0
        · exact ⟨⟨0, 1⟩, by simp [h0]⟩
        · refine ⟨⟨⟨r, hr⟩, ⟨⟨s, hs⟩, mem_nonZeroDivisors_of_ne_zero fun h => h0 (congrArg Subtype.val h)⟩⟩, ?_⟩
          simp [div_mul_cancel₀ _ h0]
      exists_of_eq := fun {x y} h => ⟨1, by rw [Subtype.ext h]⟩ }

def topFormModel_3 {g G : ℕ} (m : ∀ j, TopFormModel AlgebraicClosureCarrier (E j) g) (e : Fin G ≃ J × Fin g)
    (htop : IntermediateField.adjoin AlgebraicClosureCarrier (⋃ j, Set.range (i j)) = ⊤)
    (hT : IsTranscendenceBasis AlgebraicClosureCarrier fun n =>
      (inclusion i (fun j => (m j).ring) (e n).1 ((m (e n).1).coord (e n).2) : F)) : TopFormModel AlgebraicClosureCarrier F G where
  ring := subgroupSymplecticGroup i fun j => (m j).ring
  ring_fg := univBiUnion_2 i _ fun j => (m j).ring_fg
  isFractionRing := isFractionRingInProof_9 i _ (fun j => (m j).isFractionRing) htop
  coord n := inclusion i _ (e n).1 ((m (e n).1).coord (e n).2)
  isTranscendenceBasis := hT
  coeff := ∏ j, inclusion i _ j (m j).coeff
  coeff_ne_zero := by
    intro h
    have h' : ((∏ j, inclusion i (fun j => (m j).ring) j (m j).coeff : subgroupSymplecticGroup i fun j => (m j).ring) : F) = 0 := by
      rw [h]; rfl
    rw [SubmonoidClass.coe_finset_prod, Finset.prod_eq_zero_iff] at h'
    obtain ⟨j, -, hj⟩ := h'
    rw [inclusionIdentity_3, map_eq_zero] at hj
    exact (m j).coeff_ne_zero (Subtype.ext hj)
end

theorem isTranscendenceBasisInProof_4 {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {n : ℕ} {y : Fin n → F}
    (h : BijectiveOfRealCondition AlgebraicClosureCarrier y) : IsTranscendenceBasis AlgebraicClosureCarrier y := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := h.2
  infer_instance


theorem topFormModelCoeff_2 (hH : SubalgebraAdjoinCondition_2) (coeFinsetProd_2 : DualCondition_5) : ArithmeticAbelianHeightsCondition_380 := by
  intro logHeightInProof_12 hx'UInProof J _ E _ _ F _ _ i g G e φ x hind htop hx hφ σ hfin
  have hm : ∀ j, ∃ m : TopFormModel AlgebraicClosureCarrier (E j) g, (m.coeff : E j) = φ j ∧ ∀ k, (m.coord k : E j) = x j k :=
    fun j => ((logHeightInProof_12 AlgebraicClosureCarrier (E j) g).2 (φ j) (x j) (hx j) (hφ j)).1
  choose m hmcImpl hmxImpl using hm
  have hnorm : ∀ j, topFormModelCoeff σ (φ j) (x j) = (m j).eNNReal σ := by
    intro j
    have h := ((logHeightInProof_12 AlgebraicClosureCarrier (E j) g).1 (m j)).2 σ
    rw [hmcImpl j] at h
    convert h using 2
    funext k
    exact (hmxImpl j k).symm
  have hT : IsTranscendenceBasis AlgebraicClosureCarrier fun n =>
      (inclusion i (fun j => (m j).ring) (e n).1 ((m (e n).1).coord (e n).2) : F) := by
    refine isTranscendenceBasisInProof_4 ?_
    convert hx'UInProof J E F i g G e φ x hind htop hx hφ using 2 with n
    simp [hmxImpl]
  set subringPadicAlgCl : ∀ j, Subalgebra AlgebraicClosureCarrier (E j) := fun j => (m j).ring
  set M := topFormModel_3 i m e htop hT
  have hMc := ((logHeightInProof_12 AlgebraicClosureCarrier F G).1 M).2 σ
  have hcoeff : (M.coeff : F) = ∏ j, i j (φ j) := by
    show ((∏ j, inclusion i subringPadicAlgCl j (m j).coeff : subgroupSymplecticGroup i subringPadicAlgCl) : F) = _
    rw [SubmonoidClass.coe_finset_prod]
    simp [hmcImpl]
  have hcoord : (fun n => (M.coord n : F)) = fun n => i (e n).1 (x (e n).1 (e n).2) := by
    funext n
    show i (e n).1 ((m (e n).1).coord (e n).2 : E (e n).1) = _
    rw [hmxImpl]
  rw [hcoeff, hcoord] at hMc
  rw [hMc]
  simp_rw [hnorm] at hfin ⊢
  letI : Algebra AlgebraicClosureCarrier ℂ := σ.toAlgebra
  choose ext fIdentity using fun t => hH J E F i subringPadicAlgCl ℂ hind t
  let Q := fun (j : J) (w : Fin g → ℂ) =>
    {ρ : (m j).ring →+* ℂ // ρ.comp (algebraMap AlgebraicClosureCarrier (m j).ring) = σ ∧ ∀ k, ρ ((m j).coord k) = w k}
  let ringAutAlgebraicNumbers : ∀ j w, Q j w → (subringPadicAlgCl j →ₐ[AlgebraicClosureCarrier] ℂ) := fun j w ρ =>
    { ρ.1 with commutes' := fun c => congrArg (fun f : _ →+* ℂ => f c) ρ.2.1 }
  have hc : ∀ j k, M.coord (e.symm (j, k)) = inclusion i subringPadicAlgCl j ((m j).coord k) := by
    intro j k
    have key : ∀ p : J × Fin g, p = (j, k) →
        inclusion i subringPadicAlgCl p.1 ((m p.1).coord p.2) = inclusion i subringPadicAlgCl j ((m j).coord k) := by
      rintro _ rfl; rfl
    exact key _ (e.apply_symm_apply _)
  have hpts : ∀ z : Fin G → ℂ,
      (∑' ρ : {ρ : M.ring →+* ℂ // ρ.comp (algebraMap AlgebraicClosureCarrier M.ring) = σ ∧ ∀ n, ρ (M.coord n) = z n},
        (‖ρ.1 M.coeff‖₊ : ℝ≥0∞) ^ 2) =
      ∏ j, ∑' ρ : Q j (fun k => z (e.symm (j, k))), (‖ρ.1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2 := by
    intro z
    let MatrixRootCondition := {ρ : M.ring →+* ℂ // ρ.comp (algebraMap AlgebraicClosureCarrier M.ring) = σ ∧ ∀ n, ρ (M.coord n) = z n}
    let fwd : MatrixRootCondition → ∀ j, Q j (fun k => z (e.symm (j, k))) := fun ρ j =>
      ⟨ρ.1.comp (inclusion i subringPadicAlgCl j).toRingHom, RingHom.ext fun c => by
          have h := congrArg (fun f : _ →+* ℂ => f c) ρ.2.1
          show ρ.1 (inclusion i subringPadicAlgCl j (algebraMap AlgebraicClosureCarrier _ c)) = σ c
          rw [AlgHom.commutes]
          exact h,
        fun k => by show _ = z (e.symm (j, k)); rw [← ρ.2.2 (e.symm (j, k)), hc]; rfl⟩
    let bwd : (∀ j, Q j (fun k => z (e.symm (j, k)))) → MatrixRootCondition := fun t =>
      ⟨(ext fun j => ringAutAlgebraicNumbers j _ (t j)).toRingHom, by exact (ext _).comp_algebraMap, fun n => by
        have h1 := fIdentity (fun j => ringAutAlgebraicNumbers j _ (t j)) (e n).1 ((m (e n).1).coord (e n).2)
          (subsetAdjoinMemIUnionMem i subringPadicAlgCl (e n).1 ((m (e n).1).coord (e n).2).2)
        refine h1.trans ?_
        refine ((t (e n).1).2.2 (e n).2).trans ?_
        simp⟩
    let Φ : MatrixRootCondition ≃ ∀ j, Q j (fun k => z (e.symm (j, k))) :=
      { toFun := fwd
        invFun := bwd
        left_inv := fun ρ => by
          apply Subtype.ext
          let mvPolynomialAeval_75 : subgroupSymplecticGroup i subringPadicAlgCl →ₐ[AlgebraicClosureCarrier] ℂ :=
            { ρ.1 with commutes' := fun c => congrArg (fun f : _ →+* ℂ => f c) ρ.2.1 }
          have h : ext (fun j => ringAutAlgebraicNumbers j _ (fwd ρ j)) = mvPolynomialAeval_75 := by
            apply AlgHom.adjoin_ext
            intro y hy
            obtain ⟨j, r, hr, rfl⟩ : ∃ j, ∃ r ∈ subringPadicAlgCl j, i j r = y := by simpa using hy
            exact fIdentity _ j ⟨r, hr⟩ _
          exact congrArg AlgHom.toRingHom h
        right_inv := fun t => by
          funext j
          apply Subtype.ext
          exact RingHom.ext fun r => fIdentity _ j r _ }
    calc (∑' ρ : MatrixRootCondition, (‖ρ.1 M.coeff‖₊ : ℝ≥0∞) ^ 2)
        = ∑' ρ : MatrixRootCondition, ∏ j, (‖(Φ ρ j).1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2 := by
          refine tsum_congr fun ρ => ?_
          have hmul : ρ.1 M.coeff = ∏ j, (Φ ρ j).1 (m j).coeff := map_prod ρ.1 _ _
          rw [hmul, nnnorm_prod, ENNReal.coe_finset_prod, ← Finset.prod_pow]
      _ = ∑' t : (∀ j, Q j (fun k => z (e.symm (j, k)))), ∏ j, (‖(t j).1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2 :=
          Φ.tsum_eq (fun t => ∏ j, (‖(t j).1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2)
      _ = _ := sumIdentity_33 J (fun j => Q j (fun k => z (e.symm (j, k))))
          (fun j ρ => (‖ρ.1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2)
  have hCoeffIdentity_63 := coeFinsetProd_2 J g G e (fun j w => ∑' ρ : Q j w, (‖ρ.1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2) hfin
  unfold TopFormModel.eNNReal
  exact (lintegral_congr hpts).trans hCoeffIdentity_63

end RelIndexCondition_3

public theorem coeFinsetProd : ArithmeticAbelianHeightsCondition_380 :=
  RelIndexCondition_3.topFormModelCoeff_2 RelIndexCondition_3.subalgebraEquivMapOfInjective RelIndexCondition_3.measurableEquivPiCongrLeft


end Arithmetic.AbelianHeights.Dual

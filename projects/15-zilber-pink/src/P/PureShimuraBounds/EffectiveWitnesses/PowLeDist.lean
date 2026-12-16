import P.PureShimuraBounds.EffectiveWitnesses.TopSubringCondition
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraBounds.ZariskiClosureBounds.PriorityExample
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.Gstep
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.AckAckSuccRightLeAckSuccLeft

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.EffectiveWitnesses.TotalDegreeOneMemRangeSuccIffTheory
open Matrix PureShimura PureShimura.PadicFrobenius AckLeAckLtAckRightTheory PureShimuraBounds.K
variable {R n l : ℕ} {ι : Type} {v : ι → MatrixMvPolynomialCondition n ℂ}

theorem yMemSubmodule_2 {x : MatrixMvPolynomialCondition n ℂ} : x ∈ Submodule.span ℂ (Set.range v) ↔ ∀ φ : MatrixMvPolynomialCondition n ℂ, (∀ t, φ ⬝ᵥ v t = 0) → φ ⬝ᵥ x = 0 := by
  refine ⟨fun h φ a => Submodule.span_induction (p := fun x _ => φ ⬝ᵥ x = 0) (by rintro _ ⟨t, rfl⟩; exact a t) (dotProduct_zero _)
    (fun _ _ _ _ p q => by rw [dotProduct_add, p, q, add_zero]) (fun c _ _ p => by rw [dotProduct_smul, p, smul_zero]) h,
    fun h => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ x).1 fun f hf => ?_⟩
  obtain ⟨φ, rfl⟩ := (dotProductEquiv ℂ (Fin n)).surjective f
  exact h φ fun t => (Submodule.mem_dualAnnihilator _).1 hf _ (Submodule.subset_span ⟨t, rfl⟩)
theorem mapMatrixIdentity_5 {k : Type} [Field k] (f : k →+* ℂ) {S : Set (MatrixMvPolynomialCondition n k)} {W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (h : ∀ x ∈ S, f ∘ x ∈ W) {x}
    (hx : x ∈ Submodule.span k S) : f ∘ x ∈ W := Submodule.span_induction (p := fun x _ => f ∘ x ∈ W) h
  ((show f ∘ (0 : MatrixMvPolynomialCondition n k) = 0 from funext fun _ => map_zero f) ▸ W.zero_mem)
  (fun x y _ _ p q => (show f ∘ (x + y) = f ∘ x + f ∘ y from funext fun _ => map_add f _ _) ▸ W.add_mem p q)
  (fun c x _ p => (show f ∘ (c • x) = f c • f ∘ x from funext fun _ => map_mul f _ _) ▸ W.smul_mem _ p) hx
theorem submoduleIdentity_47 {U : CoeffConstantZeroCondition n} (h : ComplexityBounds.SubringCoeffCondition R U) : Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 U : Set (MatrixMvPolynomialCondition n ℝ))) =
    Submodule.span ℂ (Set.range fun t : {x // x ∈ U ∧ ComplexityBounds.submoduleInProof_32 R x} => comapIdentity (isAdicCompleteIdeal t.1)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨y, hy, rfl⟩
    refine mapMatrixIdentity_5 Complex.ofRealHom ?_ hy
    rintro _ ⟨x, hx, rfl⟩
    exact mapMatrixIdentity_5 (Complex.ofRealHom.comp (Rat.castHom ℝ)) (fun x a => Submodule.subset_span
      (Set.mem_range_self (f := fun t : {x // x ∈ U ∧ ComplexityBounds.submoduleInProof_32 R x} => comapIdentity (isAdicCompleteIdeal t.1)) ⟨x, a⟩)) (h hx)
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨_, t.2.1, rfl⟩, rfl⟩
theorem ncardBound_2 {β : Type} [LstSubgroupCondition ℂ β] {S : Unit × β → Prop} (b : ContainsSpecialLinearImpl R) (c : contDiffAtEqFderiv ℂ β ≤ R) (h : ElimCardValuationSubringCondition R S) {x} (hx : S ((), x)) :
    ∃ y, S ((), y) ∧ MvPolynomialMatrixCondition ℂ (A 3 R) y :=
  have z : ∀ R, contDiffAtEqFderiv ℂ Unit ≤ R := fun _ => Fintype.card_empty.trans_le (Nat.zero_le _)
  let ⟨y, p, q⟩ := (ForAllDataInProof.intermediateFieldInProof_10 Unit β R b (z _) c _ h () () x hx).1
  ⟨y, p, fun j => subringMono (ForAllDataInProof.algebraicIndependentAlgebraic_2.1 Unit β _ (ValInvImpTheory.factorialBound b) (z _) (ValInvImpTheory.powIdentity_2 c) () y (fun j => j.elim) q j) ValInvImpTheory.addIdentity_4.le⟩
set_option synthInstance.maxSize 99999 in
set_option synthInstance.maxHeartbeats 300000 in
theorem valueEqZero_838 (b : ContainsSpecialLinearImpl R) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l) (L : LieLattice n) (h1 : MatrixDerivationCondition H.L R) (h2 : MatrixDerivationCondition L R) (hvImpl : ∀ t, ComplexityBounds.submoduleInProof_32 R (v t)) :
    contDiffAtEqFderiv ℂ (FlipCondition n ℂ) ≤ A 30 R ∧ ElimCardValuationSubringCondition (A 30 R) fun p : Unit × FlipCondition n ℂ => p.2.det ≠ 0 ∧
      (∀ x, p.2 * ad H.L ℂ x = ad L ℂ (p.2 *ᵥ x) * p.2) ∧
      ∀ x : MatrixMvPolynomialCondition n ℂ, (∀ i, H.wt i ≠ 0 → x i = 0) → ∀ φ : MatrixMvPolynomialCondition n ℂ, (∀ t, φ ⬝ᵥ v t = 0) → φ ⬝ᵥ p.2 *ᵥ x = 0 := by
  have := ForAllDataInProof.intermediateFieldInProof_11.sAImpl b
  have : mulIdentity (sAImpl b) n 0 := ⟨h1.1⟩
  have z : ∀ {L : LieLattice n}, MatrixDerivationCondition L R → ∀ k, CsImpl ℂ (sAImpl b) ((L.c k).map (Int.cast : ℤ → ℂ)) 0 := fun h k =>
    ⟨fun y => subringInProof_14 (h.2 k y.1 y.2.1) (P.starIdentity b)⟩
  have := z h1
  have := z h2
  have : ∀ t, CsImpl ℂ (sAImpl b) (v t) 0 := fun t => ⟨fun y => hvImpl t y.1⟩
  clear z
  unfold ad
  exact ⟨subgroupEquivEval (sAImpl b) _ 30, aMembership_2 (sAImpl b) 30⟩
theorem selSubalgebra (derivationEqTop : PadicFrobenius.AlgebraicNumbersIsAlgebraicCondition) : TopSubringCondition (A 34) := fun D 𝔱 R selImpl b => by
  obtain ⟨-, l, H, P, m1, prodEqMul, -, maxLeMaxRightMap, modelInProof⟩ := derivationEqTop D 𝔱 selImpl b.2.1
  have B := b.1.1
  obtain ⟨H', e, σ, s, β, u, sh, m⟩ := subalgebraInProof_2.chartAtEqFderiv m1 b.1.2.1.1 (subalgebraInProof_2.rBound_8 B)
  have s' : MatrixDerivationCondition H'.L (A 1 R) := sizeInProof_2 s (subalgebraInProof_2.ackBound_17 B (by have := subalgebraInProof_2.rBound_8 B; omega))
  rw [submoduleIdentity_47 b.2.2.1] at modelInProof ⊢
  obtain ⟨c, d⟩ := valueEqZero_838 (v := fun t : {x // x ∈ 𝔱 ∧ ComplexityBounds.submoduleInProof_32 R x} => comapIdentity (isAdicCompleteIdeal t.1)) (ValInvImpTheory.factorialBound B) H' D.L s' (sizeInProof_2 b.1.2.1 (ValInvImpTheory.powIdentity_2 le_rfl))
    fun t i => subringMono ((congrArg (IsAlgebraicSubringCondition R) (Complex.ofReal_ratCast _)).mpr (comapIdentity_13 (t.2.2 i))) (ValInvImpTheory.powIdentity_2 le_rfl)
  obtain ⟨P', ⟨p1, p2, p3Impl⟩, a⟩ := ncardBound_2 (ValInvImpTheory.factorialBound (ValInvImpTheory.factorialBound B)) c d (x := P * β) ⟨((isUnit_iff_isUnit_det _).1 (prodEqMul.mul u)).ne_zero,
    fun x => by rw [mul_assoc, m, ← mul_assoc, maxLeMaxRightMap, mulVec_mulVec, mul_assoc], fun x hx => yMemSubmodule_2.1 (mulVec_mulVec x P β ▸
      modelInProof _ fun i hi => show ∑ j, β i j * x j = 0 from Finset.sum_eq_zero fun j _ => (eq_or_ne (H.wt j) 0).elim
        (fun z => mul_eq_zero_of_left (sh i j (by rwa [z, sub_zero])) _) fun z => mul_eq_zero_of_right _ (hx j (e ▸ z)))⟩
  exact ⟨l, H', P', sizeInProof_2 s' (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by omega)), fun i j => subringMono (a (i, j, ())) (by rw [ValInvImpTheory.addIdentity_4, ValInvImpTheory.addIdentity_4]), σ,
    (isUnit_iff_isUnit_det _).2 p1.isUnit, p2, fun x hx => yMemSubmodule_2.2 (p3Impl x hx)⟩
theorem powLeDist_2 {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (elimBound : PadicFrobenius.SubringCountableCondition) (derivationEqTop : PadicFrobenius.AlgebraicNumbersIsAlgebraicCondition) (g : submoduleCompletion F) (nm : ExplicitInequalitiesImpl F S) (sl : ComplexityBounds.ValuationSubringTranscendental F)
    (mod : M.CharZeroCardCondition F S fun R 𝒢 => ∀ a ∈ 𝒢, PureShimuraBounds.C.MatrixAttributeFromColsData R a) (all : M.PrimeValuationSubringCondition_2 F S) : TopSubgroupCondition (casesZero F) S :=
  selAddBound g ForAllDataInProof.denIsIntegral ForAllDataInProof.detIdentity_2 elimBound (fun D R s => (nm.nm D 3 R s ⟨by omega, dvd_rfl, P.starIdentity s.1⟩).r) sl (selSubalgebra derivationEqTop) (powBoundInProof_5 g (by omega)) mod all

end PureShimuraBounds.EffectiveWitnesses.TotalDegreeOneMemRangeSuccIffTheory

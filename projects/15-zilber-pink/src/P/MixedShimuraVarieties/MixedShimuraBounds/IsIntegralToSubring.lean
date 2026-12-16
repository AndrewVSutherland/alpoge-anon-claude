import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionExplicitCondition
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.MixedShimuraVarieties.MixedSiegelBounds.CoeffWeightedHomogeneousComponentOfModuleFinite
import P.MixedShimuraVarieties.MixedSiegelBounds.LeAddRightSelfLeFactorial
import P.SpecialClosureComplexity.HilbertFunctionBounds.ConstantZeroNumberField

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace MixedShimuraBounds.H.TXPowSubCNeZeroTheory
open MvPolynomial PureShimuraBounds.K PureShimuraBounds.K.P PureShimuraBounds.AckLeAckLtAckRightTheory
open PureShimuraBounds (ContainsSpecialLinearImpl A ElimCardValuationSubringCondition IsAlgebraicSubringCondition matrixInProof_9 LstSubgroupCondition contDiffAtEqFderiv intermediateFieldInProof_2)
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10)
open Fintype (card)
attribute [local irreducible] SiegelOptimalBounds.E
variable {R : ℕ}
theorem submoduleSubfield (i j R : ℕ) : A i (A j R) = A (i + j) R := (Function.iterate_add_apply _ i j R).symm
theorem matrixInProof_19 (i : ℕ) : Monotone (A i) := (ack_mono_right 6).iterate i
attribute [local irreducible] PureShimuraBounds.A
theorem castNeZeroNe_5 {n : ℕ} (h : 0 < n) : IsAlgebraicSubringCondition n (SiegelModularVarieties.ex (1 / n)) := by
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero h 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp <;> omega
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, SiegelModularVarieties.ex, ← Complex.exp_nat_mul, sub_eq_zero]
    exact (congrArg Complex.exp (by field_simp)).trans Complex.exp_two_pi_mul_I
theorem finrankCastPos_6 (al : PureShimuraBounds.MatrixNatCastNatAbsTheory.IntermediateFieldContainsSpecial) (b : ContainsSpecialLinearImpl R) {ι : Type} [Fintype ι] {x : ι → ℂ} (h : MixedSiegelBounds.NumberFieldFinrankCondition_4 x R R) (i : ι) : IsAlgebraicSubringCondition (A 5 R) (x i) := by
  obtain ⟨k, _, y, d, e, t⟩ := h
  have p : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have t2 : Height.mulHeight₁ (y i) ≤ Real.exp (R * R : ℕ) := (Real.log_le_iff_le_exp (Height.mulHeight₁_pos _)).1
    ((Finset.single_le_sum (f := fun j => Height.logHeight₁ (y j)) (fun j _ => Height.zero_le_logHeight₁ (y j)) (Finset.mem_univ i)).trans
      (((div_le_iff₀ p).1 t).trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.2 d) R.cast_nonneg).trans (Nat.cast_mul R R).ge)))
  obtain ⟨s, s0, s1, s2⟩ := NumberField.exists_nat_le_mulHeight₁ (y i)
  have s3Impl : s ≤ 3 ^ (R * R) := by
    have : Real.exp (R * R : ℕ) ≤ 3 ^ (R * R) := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    exact_mod_cast s1.trans (t2.trans this)
  have l1 : R * R + R * R ≤ A 1 R := containsSpecialLinearIntermediate b _
  have l2Impl : 3 ^ (R * R) ≤ A 1 R := containsSpecialLinearIntermediate b _
  have a := al (A 1 R) k (s * x i) (b.trans (rBound_3 1 R)) inferInstance (d.trans (rBound_3 1 R)) (e i ▸ mul_mem (natCast_mem k s) (y i).2)
    ⟨by
      have := map_isIntegral_int (algebraMap k ℂ) s2
      rw [map_mul, map_natCast] at this
      exact e i ▸ this, fun σ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, ← e i]
      refine (mul_le_mul (s1.trans t2) ((PureShimura.SpecialClosureComplexity.expAevalIdentity.normLeMulHeight (σ.toRingHom.comp (algebraMap k ℂ)) (y i)).trans t2) (norm_nonneg _)
        (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Nat.cast_add]
      exact Real.exp_le_exp.2 (Nat.cast_le.2 l1)⟩
  have b' : ContainsSpecialLinearImpl (A 3 (A 1 R)) := b.trans ((rBound_3 1 R).trans (rBound_3 3 _))
  have c : IsAlgebraicSubringCondition (A 3 (A 1 R)) ((s : ℤ) : ℂ) := subringInProof_14 (by rw [Nat.abs_cast]; exact Int.ofNat_le.2 (s3Impl.trans (l2Impl.trans (rBound_3 3 _)))) (starIdentity b')
  have := subringMono (subringCard_2 (subringFderivIdentity c) a (starIdentity b')) (powBoundUnfold b')
  rwa [Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 s0), submoduleSubfield, submoduleSubfield] at this
theorem submoduleSupport {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {D : ℕ} (h : submoduleInProof_10 P D (2 ^ D)) : matrixInProof_9 (2 ^ D) (map (Int.castRingHom ℂ) P) :=
  ⟨le_trans (Finset.sup_mono (support_map_subset _ _)) ((SiegelModularVarieties.IntegralClosureBounds.subgroupInProof_6.valuationEqOne_3 σ P D _ h).1.trans Nat.lt_two_pow_self.le), fun m => by
    rw [coeff_map]
    exact subringInProof_14 (c := P.coeff m) (by exact_mod_cast (SiegelModularVarieties.IntegralClosureBounds.subgroupInProof_6.valuationEqOne_3 σ P D _ h).2 m) Nat.one_le_two_pow⟩
theorem logDetEqMax {s : PureShimuraBounds.K.Sc} {α σ : Type} [LstSubgroupCondition ℂ α] [Fintype σ] (f : α → σ → ℂ) {i j k D : ℕ} [h : MvPolynomialCarrier_3 ℂ s f i] [mulIdentity s (card σ) k] [mulIdentity s D j]
    {𝒢 : Set (MvPolynomial σ ℤ)} (g : ∀ P ∈ 𝒢, submoduleInProof_10 P D (2 ^ D)) :
    logDet intermediateFieldInProof_2 s (fun _ a => ∀ P ∈ 𝒢, aeval (f a) P = 0) (max i (max j k) + 20) := by
  classical
  have : mulIdentity s (contDiffAtEqFderiv ℂ α) i := ⟨h.p.c⟩
  refine ⟨subgroupEquivEval s _ _, fun _ a _ a' e u P m => ?_⟩
  have q : logDet intermediateFieldInProof_2 s _ (max i (max j k) + 20) := (logDet.rel (T := intermediateFieldInProof_2) (h := valuationSubringInProof.aevalEqEval (s := s) (submoduleSupport (g P m)) α f i) (g := fun _ => 0)).up
  exact (MixedSiegelBounds.P.evalEqAeval_4 _ _).symm.trans (q.h _ _ _ _ e ((MixedSiegelBounds.P.evalEqAeval_4 _ _).trans (u P m)))
theorem supportEqUpdate {κ μ : Type} [Fintype κ] [Fintype μ] (b : ContainsSpecialLinearImpl R) (n : card κ ≤ R) (m : card μ ≤ R) {ζ : ℂ} (a : IsAlgebraicSubringCondition R ζ) {ρ : μ → ℂ}
    (a' : ∀ i, IsAlgebraicSubringCondition R (ρ i)) {D D' : ℕ} (d : D ≤ R) (d' : D' ≤ R) {𝓔 : Set (MvPolynomial (Option κ) ℤ)} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)}
    (e : ∀ f ∈ 𝓔, submoduleInProof_10 f D (2 ^ D)) (g : ∀ f ∈ 𝒢, submoduleInProof_10 f D' (2 ^ D')) (N : Set κ) : ElimCardValuationSubringCondition (A 1 R) fun z : κ → ℂ => ∃ t : ℂ,
      (∀ f ∈ 𝓔, aeval (fun o : Option κ => o.elim ζ (t • z)) f = 0) ∧ (∀ f ∈ 𝒢, aeval (Sum.elim ρ z) f = 0) ∧ ∀ k ∈ N, t * z k ≠ 0 := by
  have : mulIdentity (cardGt b) (card κ) 0 := ⟨n⟩
  have : mulIdentity (cardGt b) (card μ) 0 := ⟨m⟩
  have : mulIdentity (cardGt b) D 0 := ⟨d⟩
  have : mulIdentity (cardGt b) D' 0 := ⟨d'⟩
  have : CsImpl ℂ (cardGt b) ζ 0 := ⟨fun _ => a⟩
  have : CsImpl ℂ (cardGt b) ρ 0 := ⟨fun x => a' x.1⟩
  have p : ∀ o : Option κ, MvPolynomialCarrier_3 ℂ (cardGt b) (fun p : (κ → ℂ) × ℂ => (o.elim ζ (p.2 • p.1) : ℂ)) 9 := fun o => by
    rcases o with _ | k
    exacts [⟨⟨subgroupEquivEval _ _ _, natDegreeNeEval_2 _ _ (f := fun _ : (κ → ℂ) × ℂ => ζ)⟩⟩, ⟨⟨subgroupEquivEval _ _ _, natDegreeNeEval_2 _ _ (f := fun p : (κ → ℂ) × ℂ => p.2 * p.1 k)⟩⟩]
  have h1 := logDetEqMax (s := cardGt b) (fun (p : (κ → ℂ) × ℂ) (o : Option κ) => o.elim ζ (p.2 • p.1)) (h := MvPolynomialCarrier_3.productSubmodules (h := p)) e
  have h2 := logDetEqMax (s := cardGt b) (fun p : (κ → ℂ) × ℂ => Sum.elim ρ p.1) g
  have h3 : logDet intermediateFieldInProof_2 (cardGt b) (fun _ (p : (κ → ℂ) × ℂ) => ∀ k ∈ N, p.2 * p.1 k ≠ 0) 20 := ⟨subgroupEquivEval _ _ _, aMembership_2 _ _⟩
  exact addSubmonoidImp b (h := logDet.ex (h := logDet.depGt (h := h1) (h' := logDet.depGt (h := h2) (h' := h3))))
theorem oneNeZeroIsHomogeneousOne {g r M : ℕ} {𝒯} {x y : OptimalSubvarieties.elimAddCases g r M → ℂ} (h : ∀ k, x k ≠ 0 → y k ≠ 0) (o : OptimalSubvarieties.subalgebraMvPolynomial 𝒯 x) : OptimalSubvarieties.subalgebraMvPolynomial 𝒯 y :=
  ⟨o.1.imp fun _ u => ⟨u.1, Finset.prod_ne_zero_iff.2 fun c m => h _ (Finset.prod_ne_zero_iff.1 u.2 c m)⟩, fun i => (o.2 i).imp fun _ => h _⟩
theorem isIntegralToSubring (submoduleInProof_8 : OptimalSubvarieties.MBImpl) (idealIdentity : MixedSiegelBounds.SubringSubCondition_2) (eq : MixedSiegelBounds.SubringMvPolynomialCondition_2) (ht : MixedSiegelBounds.SubringLieCondition) (al : PureShimuraBounds.MatrixNatCastNatAbsTheory.IntermediateFieldContainsSpecial) : UniformBoundsGeneralPosition := fun g M lv r R finiteTypeEqSpec 𝔥 T ad sz => by
  have addLePow_2 : MixedSiegelBounds.subringInProof 6 g M := lv.mono (by norm_num) le_rfl
  have m1 : M ≤ R := (SiegelOptimalBounds.rBound 95 M).trans finiteTypeEqSpec.1
  have b : ContainsSpecialLinearImpl R := ((MixedSiegelBounds.subringInProof.factorialBound g).E 8).mono (lv.le.trans m1)
  have b0Impl : 65536 ≤ R := b
  have e1 : ∀ k ≤ 999, SiegelOptimalBounds.E k R ≤ A 1 R := fun k l => (ackBound_13 (by omega) (by omega)).trans_eq (by unfold PureShimuraBounds.A; rfl)
  have l1 : A 1 R ≤ A 6 R := monotoneIterateOfIdLeLtAckRightLe_2 (by norm_num) R
  obtain ⟨μ, μ1, ρ, 𝒢, pr, ar, fb⟩ := ht g M lv r R finiteTypeEqSpec 𝔥 T ad sz
  rw [fb]
  rintro _ _ _ z' e ⟨T', ⟨t1, t2⟩, s, s0, rfl⟩
  have o := (submoduleInProof_8 g r M _ _ (idealIdentity g M addLePow_2).good).off T' t1
  obtain ⟨c, c0⟩ := o.2 none
  obtain ⟨𝓔, q1Impl, q2Impl⟩ := eq g M addLePow_2 r R finiteTypeEqSpec (none, c)
  have : mulIdentity (cardGt b) M 0 := ⟨m1⟩
  have : mulIdentity (cardGt b) g 0 := ⟨le_of_add_le_left finiteTypeEqSpec.2⟩
  have : mulIdentity (cardGt b) r 0 := ⟨le_of_add_le_right finiteTypeEqSpec.2⟩
  have n1 : card (OptimalSubvarieties.elimAddCases g r M) ≤ A 1 R := containsSpecialLinearIntermediate b _
  have n2Impl : 8 * M ^ 2 ≤ A 1 R := containsSpecialLinearIntermediate b _
  have a : IsAlgebraicSubringCondition (A 6 R) (OptimalSubvarieties.ThetaGaloisOrbits.mvPolynomialInProof_7 M) := by
    have := subringMono (castNeZeroNe_5 (n := 8 * M ^ 2) (by have := lv.1; positivity)) (n2Impl.trans l1)
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have w : (s * OptimalSubvarieties.co M T' (none, c))⁻¹ • s • OptimalSubvarieties.co M T' = SiegelModularVarieties.F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c) T' := funext fun k => by
    simp only [SiegelModularVarieties.F.totalDegreeEqAeval, Pi.smul_apply, smul_eq_mul]; field_simp
  obtain ⟨t, u1, primrecGtUnpair, wittVector⟩ := supportEqUpdate (b.trans (rBound_3 6 R)) (n1.trans l1) ((Fintype.card_fin μ).trans_le (μ1.trans ((e1 _ (by norm_num)).trans l1))) a
    (fun i => subringMono (finrankCastPos_6 al (b.trans (SiegelOptimalBounds.rBound 180 R)) ar i) ((matrixInProof_19 5 (e1 _ (by norm_num))).trans_eq (submoduleSubfield 5 1 R)))
    ((e1 9 (by norm_num)).trans l1) ((e1 180 (by norm_num)).trans l1) (𝓔 := 𝓔) (fun f m => (q1Impl f m).1) (fun f m => (pr f m).1)
    {k | OptimalSubvarieties.co M T' k ≠ 0} _ _ _ _ (eqvInProof_4 e ((submoduleSubfield 1 6 R).trans_le (monotoneIterateOfIdLeLtAckRightLe_2 (by norm_num) R)))
    ⟨(s * OptimalSubvarieties.co M T' (none, c))⁻¹, fun f m => w ▸ (q1Impl f m).2 T' t1 c0,
      fun f m => (pr f m).2.elim fun _ h => (MixedSiegelBounds.P.aevalIff_31 ρ h ⟨s, s0, rfl⟩).2 (t2 f m),
      fun k u => mul_ne_zero (inv_ne_zero (mul_ne_zero s0 c0)) (mul_ne_zero s0 u)⟩
  obtain ⟨T'', v1, v2, v3⟩ := q2Impl (t • z') u1 (oneNeZeroIsHomogeneousOne wittVector o)
  have t0 := left_ne_zero_of_mul (wittVector _ c0)
  have pa : IdealIndRenameBindData (OptimalSubvarieties.co M T'') z' := ⟨t⁻¹ * (OptimalSubvarieties.co M T'' (none, c))⁻¹, mul_ne_zero (inv_ne_zero t0) (inv_ne_zero v2), funext fun k => by
    have : _ / _ = t * z' k := congrFun v3 k
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← div_eq_inv_mul (OptimalSubvarieties.co M T'' k), this, inv_mul_cancel_left₀ t0]⟩
  exact ⟨T'', ⟨v1, fun f m => (pr f m).2.elim fun _ h => (MixedSiegelBounds.P.aevalIff_31 ρ h pa).1 (primrecGtUnpair f m)⟩, pa⟩
end MixedShimuraBounds.H.TXPowSubCNeZeroTheory

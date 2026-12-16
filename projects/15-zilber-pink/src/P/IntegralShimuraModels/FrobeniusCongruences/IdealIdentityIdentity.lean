import P.IntegralShimuraModels.FrobeniusCongruences.ForallMemAppendSubgroup
import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.InvariantKernelsAndNorms.FundamentalDomains.ProdLeAddOfNonnegLeft
import P.IntegralShimuraModels.FrobeniusCongruences.Submodule
import P.IntegralShimuraModels.MaximalSpecialFiniteness.SubmoduleMatrix
import P.IntegralShimuraModels.FrobeniusCongruences.ToSubringCastHom

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.CardCondition_7
open PureShimura PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions Matrix PureShimuraBounds.K PureShimuraBounds.AckLeAckLtAckRightTheory PureShimura.FrobeniusCongruences.addSubgroupLam
open matrixInProof_3 (DenEqvCondition DimFinrankCondition isAlgebraicIff algebraicIndependentEqZero)
open scoped Classical

theorem subalgebraMvPolynomial_2 {s : Sc} {n b i : ℕ} (w : List (FlipCondition n ℚ)) (h : ∀ α ∈ w, subalgebraInProof_3 b α) [K.mulIdentity s n i] [K.mulIdentity s b i] [K.mulIdentity s w.length i] : subalgebraInProof_3 (s.mvPolynomialInProof_3 (i + 7)) w.prod := by
  let A : FlipCondition n ℚ → FlipCondition n ℤ := fun α => if subalgebraInProof_3 b α then of fun x y => ((b.factorial : ℚ) * α x y).num else 0
  have a : ∀ α, subalgebraInProof_3 b α → isAlgebraicIff (A α) = (b.factorial : ℚ) • α := fun α u => Matrix.ext fun x y => by
    simp only [A, if_pos u]
    exact Rat.coe_int_num_of_den_eq_one (factorialEqOne_2 (u x y))
  have c := W.expBound_2 (A := A) (H := b.factorial * (b + 1)) (fun α x y => by
    by_cases u : subalgebraInProof_3 b α
    · have e : (A α x y : ℚ) = b.factorial * α x y := congrFun (congrFun (a α u) x) y
      have := (ForAllDataInProof.denIsIntegral b _ (pNeNatDegree_3 (u x y))).1
      rw [Complex.norm_ratCast] at this
      have : |α x y| ≤ b + 1 := by exact_mod_cast this
      have : |(A α x y : ℚ)| ≤ b.factorial * (b + 1) := by rw [e, abs_mul, Nat.abs_cast]; gcongr
      exact_mod_cast this
    · simp only [A, if_neg u]
      exact abs_zero.trans_le (by positivity)) w
  have e : ∀ w : List (FlipCondition n ℚ), (∀ α ∈ w, subalgebraInProof_3 b α) → isAlgebraicIff (w.map A).prod = ((b.factorial ^ w.length : ℕ) : ℚ) • w.prod := fun w h => by
    induction w with
    | nil => simpa using matrixEqOne_5
    | cons α w k =>
      rw [List.map_cons, List.prod_cons, List.prod_cons, mulIdentity_7, a α (h α List.mem_cons_self), k fun β u => h β (List.mem_cons_of_mem _ u),
        smul_mul_smul_comm, List.length_cons, pow_succ', Nat.cast_mul]
  intro x y
  have q : w.prod x y = ((w.map A).prod x y : ℚ) * (((b.factorial ^ w.length : ℕ) : ℤ) : ℚ)⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ (by positivity)).2 ((mul_comm _ _).trans (congrFun (congrFun (e w h) x) y).symm)
  have t := K.P.starIdentity (k := 2) (s.factorialBoundIdentity (i + 6))
  rw [q]
  refine subringMono (subringCard_2 (subringInProof_14 ((c x y).trans ?_) (by omega)) (subringFderivIdentity (subringInProof_14 ?_ (by omega))) t) (s.mulEqDiagonal _ 4)
  · exact_mod_cast K.subgroupEquivEval s ((n * (b.factorial * (b + 1)) + 1) ^ w.length) (i + 6)
  · exact (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (K.subgroupEquivEval s _ (i + 6)))

theorem idealIdentityIdentity_6 (f3Impl : AdelicGaloisAction.hscalarImpl) (pderivGt : HeckeFrobenius.matrixInProof_72) (totalDegreeIffEval : ValuationSubringOneCondition) {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (G : submoduleCompletion F) (ch : RationalPointAlgebraicNumbers_5 F) (mulIdentity_8 : SubsemiringDepMatrixCondition_3 F S) (fkImpl : ContainsSpecialLinearExistsSingle F) (tor : TorsionPointsIsOfFinAddOrder F)
    (mulLePow_8 : mulIdentityEqMatrix F) (existsSubalgebraIsAlgebraic : ValuationSubringPrimeCondition_6 F) (fractionRingAlgebraMap : SubmoduleIsHomogeneousCondition F) : RationalPointAlgebraicNumbers_2 (casesZero F) S := by
  intro D M T o m R z 𝔱 ρ submoduleInProof_2
  obtain ⟨sd, -, lv, ms, -⟩ := z.sz
  have B := sd.1
  have := G.subMemSubmodule B
  have nR : D.n ≤ R := sd.2.1.1
  obtain ⟨x, pxImpl, xs⟩ := (mulIdentity_8 R T D D o 1 M m z).2 _ (pderivGt D _ 𝔱 submoduleInProof_2.1.1).1 sd.2.2
  rw [adjoinIff] at pxImpl
  refine ⟨x, pxImpl, elimInProof_4.up xs (G.valuationBound 1), fun d inrGt f fx dg h => ?_⟩
  obtain ⟨r, w, hr, -, matrixZModEqEval_2, t, u⟩ := ContainsSpecialLinearExistsSingle.ex fkImpl (maxGt (tor D _ 𝔱 M R (ValuationSubringOverCondition.factorialBoundIdentity submoduleInProof_2 sd) lv.1 lv.2.2) (impPrimeGt_2 (mulLePow_8 D 𝔱 ρ M R sd submoduleInProof_2 lv))) (F R)
  choose δ t using fun σ => t _ (NumberFieldValuationCondition_2.X.submoduleSpanMono ρ σ)
  replace u : ∀ σ, δ σ ∈ ρ.H w.V r M σ := fun σ => by
    simpa using (u σ).2 w.lt 1 1 1 (δ σ) (Nat.coprime_one_left r) (mulOneMatrix one_pos) (mul_one 1) (.one_left _) (by simpa using t σ)
  have subMembership : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D.subMembership M, o.mat g = isAlgebraicIff γ.1 := fun g => by simpa using z.is.subMembership g
  have lieLeNorm : ∀ g, o.mat g⁻¹ * o.mat g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  let E := {g | Commute (o.mat g) (isAlgebraicIff ρ.ω) ∧ subalgebraInProof_3 (F (F (F (F R)))) (o.mat g) ∧ subalgebraInProof_3 (F (F (F (F R)))) (o.mat g⁻¹)}
  have e1 : ∀ g, Commute (o.mat g) (isAlgebraicIff ρ.ω) → subalgebraInProof_3 (F (F (F R))) (o.mat g) → g ∈ E := fun g c q =>
    ⟨c, powBoundInProof_34 q, G.instInvMatrix q (lieLeNorm g) ((Fintype.card_fin _).trans_le (by omega))⟩
  have e2 : ∀ γ ∈ D.subMembership M, subringMvPolynomial (F R) γ → ∀ g, o.mat g = isAlgebraicIff γ.1 → g ∈ E ∩ m.Γ := fun γ a c g e => ⟨e1 g (e ▸ (mulIdentity_7 ..).symm.trans
    ((congrArg isAlgebraicIff (mulIdentity_85 f3Impl lv.2.1 a ρ.cenImpl.2.1)).trans (mulIdentity_7 ..))) (e ▸ powBoundInProof_34 fun i j => subringInProof_14 (c i j).1 (by omega)), (subMembership g).2 ⟨γ, a, e⟩⟩
  have l : m.Γ ≤ .closure (E ∩ m.Γ) := fun g a => by
    obtain ⟨γ, a, e⟩ := (subMembership g).1 a
    obtain ⟨g', a', e'⟩ : ∃ g' ∈ Subgroup.closure (E ∩ m.Γ), o.mat g' = isAlgebraicIff γ.1 := by
      have := ((fractionRingAlgebraMap D R sd).2.2 M lv.1 lv.2.2).1 a
      clear a e
      induction this using Subgroup.closure_induction with
      | mem γ a => exact ((o.inj.2 _).2 ⟨1, IntegralExpansions.P.subMembershipAddIff a.1⟩).imp fun g e => ⟨Subgroup.subset_closure (e2 γ a.1 a.2 g e), e⟩
      | one => exact ⟨1, one_mem _, (map_one _).trans matrixEqOne_5.symm⟩
      | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun c q => ⟨_, mul_mem p.1 q.1, by rw [map_mul, p.2, q.2, ← mulIdentity_7]; rfl⟩
      | inv γ _ p => exact p.elim fun a p => ⟨_, inv_mem p.1, left_inv_eq_right_inv (p.2 ▸ lieLeNorm a) (by rw [← mulIdentity_7, γ.mul_inv, matrixEqOne_5])⟩
    exact o.inj.1 (e'.trans e.symm) ▸ a'
  have z' := subalgebraInProof.up z (R' := F (F (F (F R))))
  have k := ch T m (F (F (F (F (F R))))) (modelInProof_2.up ms.1) E x (elimInProof_4.totalDegreeEqAeval xs) (e2 1 (one_mem _) (fun i j => by
      simp only [inv_one, Units.val_one, one_apply, and_self]; split_ifs <;> simp; omega) 1 ((map_one _).trans matrixEqOne_5.symm)).1
    (fun g a => ⟨⟨(Commute.units_inv_left (u := o.mat.toHomUnits g) a.1 :), a.2.2, (inv_inv g).symm ▸ a.2.1⟩,
      (mulIdentity_8 _ T D D o 1 M m z').1 D 1 M m g _ z' a.2.1 (by simp)⟩) l d (by omega) f fx dg fun w a c => h _ (by
      have : K.mulIdentity (monoMvPolynomial G B) D.n 6 := ⟨nR.trans ((monoMvPolynomial G B).up (i := 0))⟩
      have : K.mulIdentity (monoMvPolynomial G B) (F (F (F (F R)))) 6 := ⟨(monoMvPolynomial G B).up (i := 4)⟩
      have : K.mulIdentity (monoMvPolynomial G B) (w.map o.mat).length 6 := ⟨(List.length_map _).trans_le a⟩
      rw [map_list_prod]
      exact powBoundInProof_34 (subalgebraMvPolynomial_2 (s := monoMvPolynomial G B) _ (List.forall_mem_map.2 fun g e => (c g e).2.1)) (G.valuationBound 13)) (by
      rw [map_list_prod]
      exact Commute.list_prod_left _ _ (List.forall_mem_map.2 fun g e => (c g e).1))
  have v : ∀ y, T.ev y f = 0 ↔ T.ev (o.sec (o.pr y)) f = 0 := fun y => by
    obtain ⟨s, e⟩ := isAlgebraicInProof_150.xEqSec o y
    conv_lhs => rw [e, isAlgebraicInProof_150.ringHomEqSupport dg, mul_eq_zero, or_iff_right (pow_ne_zero _ s.ne_zero)]
  refine gEqZero_2 fun y => (v y).2 (totalDegreeIffEval D 𝔱 ρ M r w δ _ submoduleInProof_2.1 lv.1 lv.2.1 hr t (isAlgebraicInProof_150.differentiableAtInProof_3 o dg) (fun τ a γ c => ?_) _ (isAlgebraicInProof_150.stepMembershipMem o y))
  obtain ⟨g, a', rfl⟩ : ∃ g ∈ Subgroup.closure E, o.mat g = τ := by
    induction a using Submonoid.closure_induction with
    | mem _ a =>
      obtain ⟨σ, rfl⟩ := a
      obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨r, (u σ).1⟩
      refine ⟨g, Subgroup.subset_closure (e1 g ?_ ?_), e⟩ <;> rw [e]
      exacts [(u σ).2.2.1, existsSubalgebraIsAlgebraic D _ 𝔱 (F (F R)) r w M _ _ (KerIsOfFinAddOrderRangeKerData.up (ValuationSubringOverCondition.factorialBoundIdentity submoduleInProof_2 sd)) hr matrixZModEqEval_2 (u σ).1 (t σ)]
    | one => exact ⟨1, one_mem _, map_one _⟩
    | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun c q => ⟨_, mul_mem p.1 q.1, by rw [map_mul, p.2, q.2]⟩
  obtain ⟨g', e⟩ := (o.inj.2 _).2 ⟨1, IntegralExpansions.P.subMembershipAddIff c⟩
  have := (v _).1 (k _ (mul_mem a' (Subgroup.closure_mono Set.inter_subset_left (l ((subMembership g').2 ⟨γ, c, e⟩)))))
  rwa [mul_smul, o.eqv, o.eqv, pxImpl, e, traceIdentity_6] at this

end PureShimuraBounds.M.CardCondition_7

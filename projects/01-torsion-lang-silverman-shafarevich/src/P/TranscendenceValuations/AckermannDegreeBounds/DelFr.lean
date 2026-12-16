import P.TranscendenceValuations.AckermannDegreeBounds.UncurryTotalDegree
set_option autoImplicit false

namespace UniformBoundedness.ReductionModP
open Submodule mvPowerSeries_3
variable {ν : matrixInProof_2} {k Ω Y R : Type} [Field k] [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra k Ω]
  [Algebra k Y] [Algebra k R] {S : mvPowerSeries_3 ν Ω Y R} {i j a n e : ℕ} {g ρ : R}
theorem mvPowerSeries_3.addBound_654 : S.E n a ≤ S.E (n + 1) a := by
  induction n generalizing a with
  | zero => exact le_sup_left
  | succ n ih => exact sup_le_sup_left (map_mono ih) _
theorem mvPowerSeries_3.SubringLamCondition.addEqPow_12 (h : S.SubringLamCondition k) (l : ν.κ + 1 ≤ a) {c : ℕ} (hc : S.V ^ (c + ν.δ) ≤ S.submoduleInProof_109 * S.V ^ c) (l' : c ≤ a) (j : ℕ) :
    S.E n (a + j) = S.V ^ j * S.E n a := by
  have it : ∀ {n}, (∀ b ≥ a, S.E n (b + 1) = S.V * S.E n b) → ∀ j, S.E n (a + j) = S.V ^ j * S.E n a := fun s j => by
    induction j with
    | zero => rw [pow_zero, one_mul, add_zero]
    | succ j ih => rw [← add_assoc, s _ (a.le_add_right j), ih, pow_succ', mul_assoc]
  have o : ∀ b ≥ a, S.V ^ (b + 1 - (ν.κ + 1)) = S.V * S.V ^ (b - (ν.κ + 1)) := fun b u => by
    rw [Nat.succ_sub (l.trans u), pow_succ']
  refine it ?_ j
  induction n with
  | zero => exact o
  | succ n ih =>
    intro b u
    obtain ⟨i, q⟩ := Nat.exists_eq_add_of_le (show a + c ≤ b * ν.δ by nlinarith [h.two])
    have e : S.V ^ (c + ν.δ) = S.submoduleInProof_109 * S.V ^ c := hc.antisymm (mul_le.2 fun _ p _ r =>
      h.mul (h.mNePolynomial.2.2.1 p) r (add_comm _ _).le)
    have t := fun x g => (congrArg (S.T (b + 1) <| · * S.φ x * g) (pow_one S.lam)).symm.trans (h.lamEqMul b 1 x g)
    rw [E, E, Submodule.mul_sup, o b u, Nat.succ_mul, q, show a + c + i + ν.δ = a + (c + ν.δ + i) by omega, add_assoc a, it ih, it ih,
      pow_add _ _ i, e, mul_assoc S.submoduleInProof_109, ← pow_add, mul_assoc, linearMapIdentity_23]
    refine congrArg _ (le_antisymm (map_le_iff_le_comap.2 (mul_le.2 ?_)) (mul_le.2 ?_))
    · rintro _ ⟨x, p, rfl⟩ g r
      exact mem_comap.2 ((t x g).symm ▸ mul_mem_mul p (mem_map_of_mem r) : S.T (b + 1) (S.lam * S.φ x * g) ∈ _)
    · rintro x p _ ⟨g, r, rfl⟩
      exact ⟨_, mul_mem_mul (mem_map_of_mem p) r, t x g⟩
theorem existsFinrankFull (h : S.SubringLamCondition k) {Δ : R} (m : Δ ∈ S.V ^ e) (z : Δ ≠ 0) (b : ∀ n a, ν.κ + 1 ≤ a → ∀ g ∈ S.E n a, Δ * g ∈ S.V ^ (e + a - (ν.κ + 1)))
    (l : ν.κ + 1 ≤ a) {c : ℕ} (hc : S.V ^ (c + ν.δ) ≤ S.submoduleInProof_109 * S.V ^ c) (l' : c ≤ a) :
    ∃ n ≤ Module.finrank Ω (S.V ^ (e + a - (ν.κ + 1)) :), ∀ j, S.FullImpl (a + j) n e := by
  have : Module.Finite Ω (S.V ^ (e + a - (ν.κ + 1)) :) := .of_fg (FG.pow (fg_span (Set.finite_range S.x)) _)
  have u : ∀ n, (S.E n a).map (LinearMap.mulLeft Ω Δ) ≤ S.V ^ (e + a - (ν.κ + 1)) := fun n => map_le_iff_le_comap.2 (b n a l)
  obtain ⟨n, r, s⟩ : ∃ n ≤ Module.finrank Ω (S.V ^ (e + a - (ν.κ + 1)) :), S.E n a = S.E (n + 1) a := by
    by_contra! c
    have : ∀ n ≤ Module.finrank Ω (S.V ^ (e + a - (ν.κ + 1)) :) + 1, n ≤ Module.finrank Ω ((S.E n a).map (LinearMap.mulLeft Ω Δ)) :=
      fun n => n.rec (fun _ => Nat.zero_le _) fun n ih r =>
        have := Submodule.finiteDimensional_of_le (u (n + 1))
        (ih (Nat.le_of_succ_le r)).trans_lt (finrank_lt_finrank_of_lt (map_strictMono_of_injective (mul_right_injective₀ z)
          (addBound_654.lt_of_ne (c n (Nat.le_of_succ_le_succ r)))))
    exact Nat.not_succ_le_self _ ((this _ le_rfl).trans (finrank_mono (u _)))
  refine ⟨n, r, fun j => ⟨by omega, fun i _ => ?_, Δ, m, z, b _ _ (by omega)⟩⟩
  rw [← h.addEqPow_12 (by omega) hc (by omega), ← h.addEqPow_12 (by omega) hc (by omega), Nat.add_sub_cancel' (by nlinarith [h.two]), add_assoc,
    h.addEqPow_12 l hc l', s, ← h.addEqPow_12 l hc l']
  exact le_sup_right
end UniformBoundedness.ReductionModP
namespace UniformBoundedness.ReductionModP.N
open MvPolynomial IntermediateField Set Function Submodule ValuationHeightToolkit Filter
variable {Ω R : Type} [Field Ω] [Field R] [Algebra Ω R] [subringPadicAlgCl Ω] {Φ : FamImpl ℚ Ω} {ℓ : Fin (Φ.κ + 1) → subringInProof_4 Φ.M Ω} {x : Fin (Φ.M + 1) → R}
theorem subgroupInProof_3.spanIdentity_80 (g : subgroupInProof_3 Φ ℓ x) (fx : CharZeroIntermediateFieldCondition_7) (nu : ValuationSubringVolumeCondition) (aevalLeMul : CharZeroFiniteDimensionalCondition_2) {q : ℕ} {t : Fin q → Ω} (ht : IsTranscendenceBasis ℚ t) [subringPadicAlgCl R] {Y : Type} [Field Y] [subringPadicAlgCl Y]
    [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R] {y : Fin Φ.κ → Y} (hy : algebraMap Y R ∘ y = matrixInProof_43 ℓ x) (ty : adjoin Ω (range y) = ⊤) :
    ∃ c d D, ∃ S : mvPowerSeries_3 ⟨q, Φ.κ, Φ.M, Φ.δ, c, d, D⟩ Ω Y R, S.SubringLamCondition ℚ ∧ S.t = t ∧ S.y = y ∧ S.x = x ∧
      S.submoduleInProof_109 = span Ω (range (eNNRealIdentity Φ.F x)) := by
  obtain ⟨φ, u, u0, e⟩ := g.existsMatrixTrace
  obtain ⟨_, D, d, m, m1⟩ := linearIndependentMemSubmodule Y g.top (g.oneLtValuation.isIntegralIff Y g.valuationIdentity_7 fun k => ⟨y k, congrFun hy k⟩) g.ackMembership
  have isIntegralZMod : AlgebraicIndependent Ω y := .of_comp (IsScalarTower.toAlgHom Ω Y R) (by rw [IsScalarTower.coe_toAlgHom', hy]; exact g.ind)
  have b1Impl := N.trdegEqCardinal ht (isIntegralZMod.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraicAdjoin_5 _ ty (isAlgebraicAdjoin_10 y)))
  have b2Impl : IsTranscendenceBasis ℚ (algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y) := by
    convert N.trdegEqCardinal ht g.trdegEqCardinal using 1
    exact _root_.funext (Sum.rec (fun i => (IsScalarTower.algebraMap_apply Ω Y R _).symm) (congrFun hy))
  generalize hz : algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y = z at b2Impl
  have b3Impl : IsTranscendenceBasis ℚ (φ ∘ z) := (b2Impl.1.map' (f := φ.restrictScalars ℚ) φ.injective).isTranscendenceBasis_of_trdeg_le_of_finite
    b2Impl.cardinalMk_eq_trdeg.ge
  obtain ⟨E, f⟩ := (fx R _ z subringPadicAlgCl.fg b2Impl).1
  obtain ⟨⟨E', f'⟩, j0Impl⟩ := fx R _ _ subringPadicAlgCl.fg b3Impl
  replace j0Impl := j0Impl z E f
  have r : range (fun a => aeval x (ℓ a)) = insert 1 (range (algebraMap Y R ∘ y)) := by rw [Fin.range_fin_succ, g.valuationIdentity_7.2, hy]; rfl
  obtain ⟨c, c1, c2⟩ := ((nu Ω R _ _ x (fun a => aeval x (ℓ a)) 1 one_pos (fun O o => (pow_one _).trans_le (g.oneLtValuation.comapIffValuation_5 g.valuationIdentity_7 o))
    fun a => spanIffMvPolynomial.2 ⟨_, g.oneLtValuation.one a, rfl⟩).and (nu Ω R _ _ x (eNNRealIdentity Φ.F x) Φ.δ (by have := Φ.two; omega)
      (fun O o => (Φ.mNePolynomial R O x (fun _ => o _) (fun _ => o _) g.valuationIdentity_7.1).ge) (spanMembership_5 x))).exists
  rw [r, add_comm 1 c] at c1
  rw [← e, add_comm _ c] at c2
  let τ : R →ₗ[Ω] R := ⟨⟨fun a => letIToAlgebra (φ : R →+* R) (a / arithmeticEqMvPolynomial E (φ ∘ z)), fun a b => by rw [add_div]; exact map_add _ _ _⟩, fun s a => by
    change letIToAlgebra _ (s • a / _) = s • letIToAlgebra _ (a / _)
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, ← mulIdentity_157]
    exact congrArg (fun w => letIToAlgebra (φ : R →+* R) (w * _)) (φ.commutes s).symm⟩
  subst hz
  refine ⟨c, d, D, ⟨t, y, x, m, φ, u, τ⟩, ⟨⟨inferInstance, inferInstance, inferInstance⟩, Φ.two,
    ⟨(fx Ω _ t subringPadicAlgCl.fg ht).1, (fx Y _ _ subringPadicAlgCl.fg b1Impl).1, E, f, j0Impl, fun _ => rfl⟩, r.ge.trans (range_subset_iff.2 fun a => ?_), ty, m1,
    ⟨c1, fun j _ a s => ?_⟩, u0, fun s => ?_, span_le.2 (range_subset_iff.2 fun i => congrFun e i ▸ spanMembership_5 x i), c2⟩, rfl, rfl, rfl,
    congrArg (span Ω <| range ·) e⟩
  · obtain ⟨k, s⟩ := g.rat a
    exact (mem_span_range_iff_exists_fun ℚ).2 ⟨k, by simp [s, Rat.smul_def]⟩
  · have := mem_map_of_mem (f := (IsScalarTower.toAlgHom Ω Y R).toLinearMap) (aevalLeMul Ω Y R _ y a j isIntegralZMod ty fun O o => (valuationLeMul_2 o s).trans
      (pow_le_pow_left' ((g.oneLtValuation.comapIffValuation_5 g.valuationIdentity_7 o).trans (cBound_6 (Fin.cases (by rw [g.valuationIdentity_7.2, map_one]; exact le_max_left _ _)
        fun k => le_max_of_le_right (by rw [hy]; exact valuationBound_34 k)))) j))
    rwa [Submodule.map_pow, map_span, image_insert_eq, ← range_comp, AlgHom.toLinearMap_apply _ 1, map_one] at this
  · have := f'.fin
    refine @adjoinIff R R _ _ (φ : R →+* R).toAlgebra _ ℚ _ _ _ this (fun a s => (adjoin_le_iff (T := (φ.restrictScalars ℚ).fieldRange)).2
      (range_subset_iff.2 fun i => ⟨_, rfl⟩) s) ?_
    rw [← div_self j0Impl]
    exact LinearMap.congr_fun s _
theorem subgroupInProof_3.fin {Y : Type} [Field Y] [CharZero Y] [CharZero R] [Algebra Ω Y] [Algebra Y R] {q c d D t : ℕ}
    {S : mvPowerSeries_3 ⟨q, Φ.κ, Φ.M, Φ.δ, c, d, D⟩ Ω Y R} (g : subgroupInProof_3 Φ ℓ S.x) (ok : S.SubringLamCondition ℚ) (stepSub : S.submoduleInProof_109 = span Ω (range (eNNRealIdentity Φ.F S.x)))
    {G : Fin (Φ.M + 1) → Fin (Φ.M + 1) → subringInProof_4 Φ.M Ω} (hG : ∀ i, X i ^ (t + Φ.δ) - ∑ l, G i l * Φ.F l ∈ Φ.I ∧ ∀ l, (G i l).IsHomogeneous t) :
    ∃ a n e, S.FullImpl a n e ∧ S.FullImpl (a + 1) n e ∧ S.E n (a + 1) = S.V * S.E n a ∧ a + 1 ≤ (Φ.M + 1) * (t + Φ.δ + 3) := by
  have hc : S.V ^ ((Φ.M + 1) * (t + Φ.δ) + Φ.δ) ≤ S.submoduleInProof_109 * S.V ^ ((Φ.M + 1) * (t + Φ.δ)) := fun a m => by
    obtain ⟨P, p, rfl⟩ := spanIffMvPolynomial.1 m
    rw [aeval_def, eval₂_eq']
    refine sum_mem fun α s => ?_
    rw [← Algebra.smul_def]
    refine smul_mem _ _ ?_
    have w : ∑ i, α i = (Φ.M + 1) * (t + Φ.δ) + Φ.δ :=
      (Finsupp.degree_eq_sum α).symm.trans (by_contra fun n => mem_support_iff.1 s (p.coeff_eq_zero n))
    obtain ⟨i, -, b⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (f := fun _ => t + Φ.δ) (g := α)
      (by rw [w, Finset.sum_const, Finset.card_fin]; exact Nat.le_add_right _ _)
    obtain ⟨r, b⟩ := Nat.exists_eq_add_of_le b
    have u := g.valuationIdentity_7.1 _ (hG i).1
    rw [map_sub, map_pow, aeval_X, map_sum, sub_eq_zero] at u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), b] at w
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), b, pow_add, u, Finset.sum_mul, Finset.sum_mul]
    refine sum_mem fun l _ => ?_
    rw [map_mul, mul_comm (aeval _ (G i l)), mul_assoc, mul_assoc]
    have v := fun j r => S.V.pow_mem_pow (subset_span (mem_range_self j)) r
    exact Submodule.mul_mem_mul (stepSub.ge (subset_span ⟨l, rfl⟩)) (ok.mul (spanIffMvPolynomial.2 ⟨_, (hG i).2 l, rfl⟩) (ok.mul (v i r)
      (ReductionModP.prodMemDep_2 fun j => v j _) le_rfl) (Nat.le_of_add_le_add_right (b := Φ.δ) (Eq.le (.trans (by ring) w))))
  have k : Φ.κ + 1 ≤ Φ.M + 1 := by
    have := trdeg_le_of_surjective (Ideal.Quotient.mkₐ Ω Φ.I) (Ideal.Quotient.mkₐ_surjective Ω Φ.I)
    rw [Φ.dim, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast] at this
    exact_mod_cast this
  obtain ⟨e, Δ, m, z, b⟩ := ok.den
  obtain ⟨n, -, f⟩ := existsFinrankFull (a := (Φ.M + 1) * (t + Φ.δ) + (Φ.κ + 1)) ok m z b (Nat.le_add_left _ _) hc (Nat.le_add_right _ _)
  exact ⟨_, n, e, f 0, f 1, (ok.addEqPow_12 (Nat.le_add_left _ _) hc (Nat.le_add_right _ _) 1).trans (congrArg (· * _) (pow_one _)),
    show (Φ.M + 1) * (t + Φ.δ) + (Φ.κ + 1) + 1 ≤ _ by rw [mul_add _ _ 3]; omega⟩
open Matrix
theorem topIntermediateField (fx : CharZeroIntermediateFieldCondition_7) (mv : IsAlgClosedCharZeroCondition_3) (nu : ValuationSubringVolumeCondition) (aevalLeMul : CharZeroFiniteDimensionalCondition_2) (finValuationFrame : FullCondition_3) : SmallPointsDescent.CharZeroFamCondition_3 := by
  intro Ω _ _ Φ t₀ G₀ hG
  have : subringPadicAlgCl Ω := { fg := Φ.top ▸ IntermediateField.fg_adjoin_of_finite (finite_range _), reg := Φ.reg }
  obtain ⟨R, _, _, ℓ, x, g⟩ := existsSubgroup Φ
  have := coeffIffRange g.top g.idealMemAdjoin
  obtain ⟨q, t, ht, prodEvalIdentity⟩ : ∃ q, ∃ t : Fin q → Ω, IsTranscendenceBasis ℚ t ∧ range t ⊆ range Φ.b := by
    have := isAlgebraicAdjoin_5 (Algebra.adjoin ℚ (range Φ.b)) Φ.top (isAlgebraicAdjoin_10 _)
    obtain ⟨s, a, b⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (range Φ.b)
    have := ((finite_range _).subset a).fintype
    exact ⟨_, _, (isTranscendenceBasis_equiv (Fintype.equivFin s).symm).2 b, range_subset_iff.2 fun i => a (Subtype.coe_prop _)⟩
  obtain ⟨Y, _, _, _, _, y, hy, ty⟩ : ∃ (Y : Type) (_ : Field Y) (_ : Algebra Ω Y) (_ : Algebra Y R) (_ : IsScalarTower Ω Y R)
      (y : Fin Φ.κ → Y), algebraMap Y R ∘ y = matrixInProof_43 ℓ x ∧ adjoin Ω (range y) = ⊤ := ⟨_, _, _, _, inferInstance, adjoinIdentity_3 Ω (matrixInProof_43 ℓ x)⟩
  have := coeffIffRange ty fun c h => by
    obtain ⟨d, e⟩ := IntermediateField.mem_bot.1 (g.idealMemAdjoin _ (h.algebraMap (A := R)))
    exact IntermediateField.mem_bot.2 ⟨d, (algebraMap Y R).injective ((IsScalarTower.algebraMap_apply Ω Y R d).symm.trans e)⟩
  obtain ⟨c, d, D, S, ok, rfl, rfl, rfl, stepSub⟩ := g.spanIdentity_80 fx nu aevalLeMul ht hy ty
  obtain ⟨a, n, e, pairIdentity, f1, em, expInProof_15⟩ := g.fin ok stepSub hG
  have qs : q ≤ Φ.s := by
    choose f hf using range_subset_iff.1 prodEvalIdentity
    simpa using Fintype.card_le_of_injective f fun i j r => ht.1.injective ((hf i).symm.trans (r ▸ hf j))
  obtain ⟨Δ, -, z, del⟩ := pairIdentity.del
  have o : ∀ a, 1 ∈ S.E n a := fun a => S.powBoundInProof_208 (one_le.1 (one_le_pow_of_one_le' g.ackMembership _))
  obtain ⟨A, G, hA⟩ := g.countableLeIntermediateField (fun i => S.E n (a + i)) z (o _) em del
  refine ⟨A, fun i => a + i, fun i => (Nat.add_le_add_left i.is_le a).trans expInProof_15, fun i m ν => ?_⟩
  by_cases ex : ∃ (K : Type) (_ : Field K) (_ : Algebra Ω K) (z : Fin m → _ → K), subgroupInProof_4 Φ.I ℓ Ω z ∧ adjoin Ω (range (uncurry z)) = ⊤
  swap
  · exact ⟨1, by simp, fun L _ _ _ _ _ _ _ w _ h _ => let ⟨_, z, _, p⟩ := g.pts h; absurd ⟨_, _, _, z, p⟩ ex⟩
  obtain ⟨K, _, _, w, p, mapDomainEqDegree⟩ := ex
  have := coeffIffRange mapDomainEqDegree fun c => g.oneLtValuation.idealMemAdjoin p mapDomainEqDegree
  choose ι hι using fun i => g.hom (p.1 i) (p.ackMembership i)
  obtain ⟨-, i2Impl, i3Impl⟩ := algebraMapEqPow g.valuationIdentity_7.1 ν
  have s0 : 0 < Φ.δ ^ ν := pow_pos (by have := Φ.two; omega) ν
  obtain ⟨k, hk⟩ := (nu Ω R _ _ S.x _ _ s0 (fun O o => (i3Impl O (fun _ => o _) fun _ => o _).ge) fun j => i2Impl (subset_span ⟨j, rfl⟩)).exists
  obtain ⟨E, fr⟩ := (fx K _ (S.Z ι) subringPadicAlgCl.fg (by
    convert trdegEqCardinal ht (p.2.isTranscendenceBasis_iff_isAlgebraic.2 (g.oneLtValuation.vanishingIdealIff p.1 mapDomainEqDegree)) using 1
    exact _root_.funext (Sum.rec (fun _ => rfl) fun r => show ι r.1 (algebraMap Y R (S.y r.2)) = matrixInProof_43 ℓ (w r.1) r.2 by
      rw [← hι, matrixIdentity_168, ← hy]; rfl))).1
  obtain ⟨M, sp, hM⟩ := finValuationFrame _ (a + i) n e Ω Y R S ok ((Fin.forall_fin_two (p := fun i : Fin 2 => S.FullImpl (a + i) n e)).2 ⟨pairIdentity, f1⟩ i) K m ι _
    ((eNNRealIdentity Φ.F)^[ν] S.x) _ k _ Φ.b ⟨E, fr⟩ s0 (le_antisymm (by rw [pow_add]; exact mul_le_mul_left i2Impl _) hk) prodEvalIdentity
    fun O o b => (i3Impl O (fun c => IsScalarTower.algebraMap_apply ℚ Ω R c ▸ o c) b).ge
  have ne : M.Nonempty := nonempty_iff_ne_empty.2 fun t => by
    have : 1 ≤ span Ω M := sp.symm ▸ Finset.one_le_prod' fun r _ => Submodule.one_le.2 (Submodule.mem_map.2 ⟨1, o _, map_one (ι r)⟩)
    rw [t, span_empty, Submodule.one_le, Submodule.mem_bot] at this
    exact one_ne_zero this
  obtain ⟨C, C0, hC⟩ := detNeSum (Ω := Ω) (fun J : Fin m → Fin (A.r i) => ∏ r, ι r (G i (J r))) ne (by rw [sp, ← prodGt_16, (hA i).1])
  refine ⟨C, C0, fun L _ _ _ _ n' D' y' v cr h hy' => ?_⟩
  obtain ⟨u, w', hu, p', hAlgebraMapIdentity_31⟩ := g.pts h
  generalize adjoin Ω (range (uncurry v)) = F at u w' hu p' hAlgebraMapIdentity_31 hy' ⊢
  obtain ⟨ψ, hψ⟩ := existsIsFractionRingAeval mapDomainEqDegree (g.oneLtValuation.aevalIff_33 p p')
  have ev : ∀ r, v r = (u r : L) • ((F.val.comp ψ).comp (ι r) ∘ S.x) := fun r => (hu r).2.trans (_root_.funext fun j =>
    congrArg (fun a : F => (u r : L) * a) ((hψ (r, j)).symm.trans (congrArg ψ (congrFun (hι r) j).symm)))
  have sj : ∀ b : F, ∃ c, ψ c = b := fun b => (adjoin_le_iff (T := ψ.fieldRange)).2 (range_subset_iff.2 fun s => ⟨_, hψ s⟩)
    (hAlgebraMapIdentity_31.ge (IntermediateField.mem_top (x := b)))
  obtain ⟨j, j0Impl, hj⟩ := mv K L _ (F.val.comp ψ).toRingHom _ E n' D' y' fr cr fun r =>
    (sj ⟨y' r, hy' r⟩).imp fun _ e => congrArg Subtype.val e
  have mvPolynomialInProof : (∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ =>
    mul_ne_zero (pow_ne_zero _ (hu r).1) ((map_ne_zero _).2 ((map_ne_zero _).2 z))
  refine ⟨F.val ((ψ j * ∏ r, u r ^ (a + i)) / ∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)), by rw [coe_val]; exact SetLike.coe_mem _,
    (map_ne_zero _).2 (div_ne_zero
    (mul_ne_zero ((map_ne_zero _).2 j0Impl) (Finset.prod_ne_zero_iff.2 fun r _ => pow_ne_zero _ (hu r).1)) mvPolynomialInProof), fun J O U differentiableOnIdentity => ?_⟩
  obtain ⟨analyticAtInProof, u', r', E', fr', natDegreeBound, le⟩ := hj O U differentiableOnIdentity
  have key := move _ O ((hM _ (hC J) _ u' r' E' fr' natDegreeBound).trans_le (mul_le_mul_left (pow_le_pow_right' (le_max_left _ _)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right qs 1))) _)) (c := fun r => (u r : L)) fun r t => (hu r).1 (Subtype.ext t)
  have e1 : (C.map (algebraMap Ω L) *ᵥ evalEqSum (A.P i) v) J =
      F.val ((∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)) * ψ (∑ J', C J J' • ∏ r, ι r (G i (J' r)))) := by
    simp only [mulVec, dotProduct, evalEqSum, ev, hsmImpl (A.hom i _), polynomialIdentity_3, (hA i).2, map_sum, map_prod, map_mul, map_pow, Finset.mul_sum,
      Algebra.smul_def (C J _), AlgHom.commutes, Finset.prod_mul_distrib, map_apply, AlgHom.comp_apply]
    exact Finset.sum_congr rfl fun _ _ => (mul_left_comm _ _ _).trans ((congrArg _ (mul_left_comm _ _ _)).trans (mul_assoc _ _ _).symm)
  generalize ∑ J', C J J' • ∏ r, ι r (G i (J' r)) = γ at key e1
  have e2 := fun r => (congrArg (eNNRealIdentity Φ.F)^[ν] (ev r)).trans (powIdentity_57 _ _ ν)
  beta_reduce
  simp only [e2]
  rw [e1, ← map_mul, ← mul_assoc, div_mul_cancel₀ _ mvPolynomialInProof, show algebraMap Ω L ∘ Φ.b = (F.val.comp ψ).toRingHom ∘ algebraMap Ω K ∘ Φ.b from
    _root_.funext fun s => ((F.val.comp ψ).commutes _).symm]
  refine lt_of_le_of_lt ((pow_le_pow_left' ?_ _).trans_eq (mul_pow _ _ _)) (mul_lt_mul_of_pos_left key
    (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 analyticAtInProof)) _))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_left le (O.valuation (F.val (ψ γ) * ∏ r, (u r : L) ^ (a + i)))).trans_eq ?_) <;>
    simp only [← map_mul O.valuation] <;> congr 1 <;> simp <;> ring
end UniformBoundedness.ReductionModP.N
open UniformBoundedness.ReductionModP in
theorem SmallPointsDescent.matrixInProof_20.finInProof_2 : SmallPointsDescent.CharZeroFamCondition_3 := N.topIntermediateField isAlgebraicFieldDual move spanBound algebraicIndependentMemAdjoin
  (ratSec charPOfInjectiveAlgebraMapAlgebra (UniformBoundedness.ReductionModP.totalDegreeEqAeval charPOfInjectiveAlgebraMapAlgebra differentiableAtEqToP isMaximalIffAlgebraMap) freeAlgebraLePow isIntegralIdeal evalEqPow indFinBasis (subtypeEqIdeal evalEqPow) (isIntegralToSubring evalEqPow indFinBasis) (val evalEqPow indFinBasis charPOfInjectiveAlgebraMapAlgebra differentiableAtEqToP isMaximalIffAlgebraMap) aevalEqRange finValuation)

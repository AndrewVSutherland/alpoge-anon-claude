import P.SiegelThetaBounds.ThetaMapImages.TowConst

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex SiegelModularVarieties.IntegralClosureBounds SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open MvPolynomial (aeval eval monomial)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelModularVarieties.GaloisOrbitLemmas (SubringValuationCondition IsAlgebraicValuationCondition natDegreeNeEval_2)
open scoped IntermediateField
open NumberField PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory Classical

theorem existsMvPolynomialIdeal (mono : CharZeroIsAlgClosedCondition_32) {κ : Type} [Fintype κ] (G : subalgebraInProof_8 κ) : ∃ (Ψ : Finset G.K) (N e : ℕ) (h : MvPolynomial κ ℤ), 0 < N ∧ 0 < e ∧
    (∀ ψ ∈ insert 0 Ψ, ψ ∈ subringInProof_15 G.x) ∧ (∀ o, G.M * G.ξ o ∈ insert 0 Ψ) ∧ (∀ a, ∃ t : Fin G.n → G.K, DepCondition Ψ N e a t) ∧ aeval G.ξ h ≠ 0 ∧
    ∀ pt : subringInProof_12 G.x →+* ℂ, aeval (fun o => val pt (G.ξ o)) h ≠ 0 → ∀ ψ ∈ Ψ, val pt ψ ≠ 0 := by
  obtain ⟨Ψ, N, e, sub, inlInr_2, e0, hΨ, tow⟩ := mono G.n G.K G.x ((Finset.univ.image fun o => G.M * G.ξ o).erase 0) G.bas.1 fun φ h => by
    obtain ⟨a, h⟩ := Finset.mem_erase.1 h
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 h
    exact ⟨a, G.int o⟩
  obtain ⟨F, subfieldInProof_4, hF⟩ := IsPrimeMvPolynomialCondition.fNeMvPolynomial Ψ fun ψ h => (hΨ ψ h).2
  obtain ⟨h, submoduleGt_4⟩ := addMemIoc (mvPolynomialInProof_8 G.ξ).range G.mNePolynomial (f := F) le_rfl
  replace submoduleGt_4 : aeval G.ξ h = G.M ^ F.totalDegree * mvPolynomialInProof_8 G.x F := submoduleGt_4
  refine ⟨Ψ, N, e, h, inlInr_2, e0, Finset.forall_mem_insert _ _ _ |>.2 ⟨zero_mem _, fun ψ h => (hΨ ψ h).2⟩, fun o => Finset.mem_insert.2
    (or_iff_not_imp_left.2 fun a => sub (Finset.mem_erase.2 ⟨a, Finset.mem_image_of_mem _ (Finset.mem_univ o)⟩)), tow,
    submoduleGt_4 ▸ mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 G.pos.ne')) ((map_ne_zero_iff _ (injectiveInProof_14 G.bas.1)).2 subfieldInProof_4), fun pt a ψ b c => a ?_⟩
  rw [← mvPolynomialIdentity_3 pt G.aMembership, submoduleGt_4, ← div_mul_cancel₀ (mvPolynomialInProof_8 G.x F) (hΨ ψ b).1, ← mul_assoc,
    algebraMapInProof_2 pt (mul_mem (pow_mem (natCast_mem _ _) _) (aMembership_6 (hF ψ b))) (aMembership_6 (hΨ ψ b).2), c, mul_zero]

theorem spanBound_4 : SubmoduleConditionTorsionPoints := by
  intro mvPolynomialMemP eqn mono loc hB hH D C ζ z m₀ aevalIff_3
  choose Ψ N e h inlInr_2 e0 hΨ constantCoeffEqAdd tow h0 nz using existsMvPolynomialIdeal mono (κ := Option (Fin (C.r 3)))
  choose ℒ fin gen evalEqFderiv using fun c₀ => mvPolynomialEqRange mvPolynomialMemP z.1 none
    {s | ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ s = fun o : Option _ => o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ x)} (by rintro _ ⟨_, _, _, rfl⟩; rfl) h h0
  have off : ∀ c₀, ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → subalgebraMvPolynomial C (totalDegreeEqAeval (C.θ 3) c₀ x) := fun c₀ x a b =>
    ((C.base 3 three_pos dvd_rfl).1.model.aevalIdentity_3 x a).imp fun T t => ⟨t.1, Finset.prod_ne_zero_iff.2 fun c d =>
      div_ne_zero (Finset.prod_ne_zero_iff.1 t.2 c d) b⟩
  let ι := {i : Fin (C.r 3) × subalgebraInProof_8 (Option (Fin (C.r 3))) | i.2 ∈ ℒ i.1 ∧ subalgebraMvPolynomial C fun c => i.2.j (i.2.ξ (some c))}
  have : Finite ι := ((Set.finite_univ.prod (Set.finite_iUnion fin)).subset fun i a => ⟨trivial, Set.mem_iUnion.2 ⟨_, a.1⟩⟩).to_subtype
  choose p₀ x0 n₀ hj using fun i : ι => show ∃ p ∈ D.X, C.θ 3 p i.1.1 ≠ 0 ∧ ∀ o, i.1.2.j (i.1.2.ξ o) = o.elim ζ (totalDegreeEqAeval (C.θ 3) i.1.1 p) by
    obtain ⟨⟨c₀, G⟩, a, b⟩ := i
    obtain ⟨𝓔, q⟩ := eqn D C ζ z c₀
    obtain ⟨g1, g2⟩ := gen c₀ G a
    obtain ⟨p, p1, p2, p3Impl⟩ := (q _ b).1 fun f c => by
      have := congrArg G.j.toIntAlgHom (g2 f (by rintro _ ⟨x, d, d', rfl⟩; exact (q _ (off _ x d d')).2 ⟨x, d, d', rfl⟩ f c))
      rw [map_zero, MvPolynomial.comp_aeval_apply] at this
      rw [← this]
      exact congrArg (aeval · f) (funext fun o => by cases o; exacts [g1.symm, rfl])
    exact ⟨p, p1, p2, Option.forall.2 ⟨g1, fun c => (congrFun p3Impl c).symm⟩⟩
  obtain ⟨m, hm⟩ := Finite.bddAbove_range fun i : ι => Fintype.card (submoduleSubmoduleZMod (C.r 3) (↥(insert 0 (Ψ i.1.2)) ⊕ Fin i.1.2.n))
  choose cc hcc using fun i : ι => valuationLtPow (m := m) (m₀ := m₀) loc hB hH z aevalIff_3 i.1.2 (inlInr_2 _) (e0 _) (hΨ _) (constantCoeffEqAdd _) (x0 i) (n₀ i) (hj i)
    (Function.Embedding.nonempty_of_card_le ((hm ⟨i, rfl⟩).trans_eq (Fintype.card_fin m).symm)).some (tow _)
  obtain ⟨c, hc⟩ := Finite.bddAbove_range cc
  obtain ⟨d, hd⟩ := (SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.const (C.r 3 + 1)).mul (((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.const (C.r 3 + 1)).mul .idImpl).pow c)
  refine ⟨m, d + c, fun y k η U N₀ P v 𝒬 hinImpl hs sumBound hpr BinaryPolynomialImpl hk hQ => ?_⟩
  replace hd := (hd P BinaryPolynomialImpl).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have hValuePos_3 := hs.1
  have PP : P ≤ (C.r 3 + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos _)
  rw [add_mul _ 1 (_ ^ c), one_mul] at hd
  refine (PostCarrier.cardInProof_36 (W := submoduleResidueField C ζ m₀ m (d + c) B η y v) (n := ((C.r 3 + 1) * P) ^ c)
    (b := η / ((C.r 3 + 1) * P : ℕ) + (((C.r 3 + 1) * P) ^ c : ℕ)) (fun c₀ p => C.θ 3 y c₀ ≠ 0 ∧ p.Prime ∧ ∃ O : ValuationSubring ℂ,
      O.valuation (p : ℂ) < 1 ∧ (∀ c, totalDegreeEqAeval (C.θ 3) c₀ y c ∈ O) ∧ ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c) < 1)
    (by positivity) (fun p b => ?_) fun c₀ s ⟨p, b⟩ g => ?_).mono (fun _ => id) (by rw [Fintype.card_fin]; omega) ?_
  · obtain ⟨pp, O, vp, supportLeLog, -⟩ := hQ p b
    obtain ⟨c₀, a1, a2, a3⟩ := supportLeLog.2 nofun
    exact ⟨c₀, a2, pp, O, vp, a1, a3⟩
  · obtain ⟨G, a1, a2, pt, a3⟩ := evalEqFderiv c₀ _ ⟨y, hinImpl.1, (g p b).1, rfl⟩
    have o : subalgebraMvPolynomial C fun c => G.j (G.ξ (some c)) := (off c₀ y hinImpl.1 (g p b).1).imp fun T t => ⟨t.1, Finset.prod_ne_zero_iff.2 fun c d =>
      (map_ne_zero G.j).2 fun q => Finset.prod_ne_zero_iff.1 t.2 c d ((a3 (some c)).symm.trans (by rw [q, valueEqZero_2]))⟩
    have l := hc ⟨⟨(c₀, G), a1, o⟩, rfl⟩
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc ⟨(c₀, G), a1, o⟩ y k η U N₀ v _ s pt hinImpl hs sumBound hpr (BinaryPolynomialImpl.trans PP) (hk.trans PP) (g p b).1 a3
      (nz G pt (by rwa [funext a3])) fun p b => (g p b).2).mono (fun _ h => h.mono hValuePos_3 (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg hValuePos_3 P0.le]

end PureShimura.H.U

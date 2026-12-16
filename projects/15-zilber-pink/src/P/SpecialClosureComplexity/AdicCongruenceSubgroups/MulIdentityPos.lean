import P.SpecialClosureComplexity.AdicCongruenceSubgroups.IdealInclusion

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.NormNatCastEqOneIffPadicTheory
open Matrix L
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
open W (aevalIff_2)
theorem mulIff_2 {n : ℕ} {K : Type} [Field K] {a b k : GL (Fin n) K} : k ∈ comapIffValuation_2 {a.1, b.1} ↔ a * k = k * a ∧ b * k = k * b :=
  ⟨fun h => have := ((Submonoid.mem_units_iff _ _).1 h).1
    ⟨Units.ext (this _ (.inl rfl)), Units.ext (this _ (.inr rfl))⟩, fun h =>
    have : ∀ z ∈ ({a.1, b.1} : Set _), z * k.1 = k.1 * z := by
      rintro _ (rfl | rfl); exacts [congrArg Units.val h.1, congrArg Units.val h.2]
    (Submonoid.mem_units_iff _ _).2 ⟨this, fun z c => Commute.units_inv_right (this z c)⟩⟩
theorem detIffCard {n N : ℕ} {a a' : subalgebraInProof_2 n} (h : MvPolynomialIsHomogeneousCondition_2 N a.1) (e : ∀ l : PrImpl, ∃ κ, Bd (subIffIdeal l) 1 κ ∧ existsCastSubmatrix l a' = κ⁻¹ * existsCastSubmatrix l a * κ) : MvPolynomialIsHomogeneousCondition_2 N a'.1 :=
  (detIff h.1).1 fun l => by
    obtain ⟨κ, p, q⟩ := e l
    simpa [q] using cardInProof_3 (cardInProof_3 (castMatrixLinearCombination p) ((detIff h.1).2 h l) one_pos.le (by positivity)) p (by positivity) one_pos.le
theorem mulIdentityPos_2 (quotientGroup : SubalgebraSubMembershipCondition) (degreeEqPow : SubmoduleCardCondition_2) : SubgroupAevalIffCondition := fun n => by
  classical
  obtain ⟨c, h0⟩ := quotientGroup n
  refine ⟨c, fun D k r z Δ N M δ w g hn em d1 x hx mulIdentity_9 => ?_⟩
  have m := g.pos.2.1
  have n1 : ∀ l ∉ g.T, ‖(M : ℚ_[l.1])‖ = 1 := fun l h =>
    Padic.norm_natCast_eq_one_iff.2 (l.2.coprime_iff_not_dvd.2 (mt (g.pos.2.2.2 l).2 h))
  choose 𝒱 v1 v2 v3 using fun l => (g.lo l).differentiableOnIdentity
  obtain ⟨j, U, y, d, a1, a2, a3⟩ := h0 D k r z Δ N M (∏ l ∈ g.T, g.I l) g.Γ (fun e => {a | a ∈ Q D ∧ e.1 ≠ 1 ∧
    (∀ a ∈ [e.1, e.2], a ∈ Q D ∧ MvPolynomialIsHomogeneousCondition_2 N a.1) ∧ (∀ l ∉ g.T, existsCastSubmatrix l.1 a ∈ submonoidInProof_2 D M l) ∧ ∀ l : g.T, ∃ κ ∈ subgroupInProof_7 D.L l.1,
      existsCastSubmatrix l.1 e.1 = κ⁻¹ * existsCastSubmatrix l.1 δ * κ ∧ existsCastSubmatrix l.1 e.2 = κ⁻¹ * existsCastSubmatrix l.1 w * κ ∧ ↑(κ * existsCastSubmatrix l.1 a) ∈ 𝒱 l}) hn em (maxIdentity g) fun e =>
    ⟨fun a ⟨b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ => ⟨b1Impl, b2Impl, b3Impl, fun γ hγ => by
      obtain ⟨g1, g2⟩ := (subMembershipIff three_pos dvd_rfl).1 hγ
      have t : ∀ a ∈ [e.1, e.2], γ * a * γ⁻¹ ∈ Q D ∧ MvPolynomialIsHomogeneousCondition_2 N (γ * a * γ⁻¹).1 := fun a p => ⟨mul_mem (mul_mem g1 (b3Impl a p).1) (inv_mem g1),
        detIffCard (b3Impl a p).2 fun l => ⟨_, castMatrixLinearCombination (submonoidMemUnitsIff (g2 l)), by rw [map_mul, map_mul, map_inv, inv_inv]⟩⟩
      refine ⟨mul_mem g1 b1Impl, fun o => b2Impl (by simpa using o), List.forall_mem_cons.2 ⟨t _ (by simp), List.forall_mem_singleton.2
        (t _ (by simp))⟩, fun l p => ?_, fun l => ?_⟩
      · rw [map_mul]
        exact mul_mem (mvPolynomialBound_7 (norm_nonneg _) ((logBound_23 3).trans (n1 l p).ge) (logBound_23 M) (g2 l)) (b4Impl l p)
      · obtain ⟨κ, k1Impl, k2Impl, k3, k4⟩ := pointSubmoduleLePow l
        refine ⟨_, mul_mem k1Impl (inv_mem (g2 l)), ?_, ?_, by rwa [map_mul, mul_assoc, inv_mul_cancel_left]⟩ <;>
          simp only [map_mul, map_inv, k2Impl, k3] <;> group⟩, by
      generalize_proofs
      set S : Set (subalgebraInProof_2 D.n) := {a | _} with hS
      obtain o | ⟨a₀, p₀⟩ := S.eq_empty_or_nonempty
      · exact ⟨∅, Nat.zero_le _, fun a p => absurd (o ▸ p) (Set.notMem_empty a)⟩
      choose κ k1Impl k2Impl k3 _ using p₀.2.2.2.2
      have t : ∀ a : S, ∀ l : g.T, ↑(κ l * existsCastSubmatrix l.1 a.1) ∈ 𝒱 l := fun a l => by
        obtain ⟨κ', u1, primrecGtUnpair, wittVector, u4⟩ := a.2.2.2.2.2 l
        have t : ∀ s : SubsemiringDepSubringCondition D.n l.1, (κ l)⁻¹ * s * κ l = κ'⁻¹ * s * κ' → s * (κ l * κ'⁻¹) = κ l * κ'⁻¹ * s := fun s p =>
          calc _ = κ l * ((κ l)⁻¹ * s * κ l) * κ'⁻¹ := by group
            _ = _ := by rw [p]; group
        have := v2 l (κ l * κ'⁻¹) ⟨(subgroupInProof_7 _ _).mul_mem (k1Impl l) (inv_mem u1), mulIff_2.2 ⟨t _ ((k2Impl l).symm.trans primrecGtUnpair), t _ ((k3 l).symm.trans wittVector)⟩⟩ _ u4
        rwa [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc, inv_mul_cancel_left] at this
      obtain ⟨R, -, r2, addBound⟩ := submoduleZModEqAlg Set.univ fun (a : S) (l : g.T) => (⟨_, t a l⟩ : 𝒱 l)
      refine ⟨R.image (↑), Finset.card_image_le.trans (r2.trans ?_), fun a p => ?_⟩
      · rw [Fintype.card_pi, ← g.T.prod_coe_sort]
        exact Finset.prod_le_prod fun l _ => (Fintype.card_coe _).trans_le (v1 l)
      obtain ⟨b, u, v⟩ := addBound ⟨a, p⟩ trivial
      refine ⟨b, Finset.mem_image_of_mem _ u, (iffThreePosDvdRfl_2 g).2 ⟨mul_mem (inv_mem b.2.1) p.1, fun l => ?_⟩⟩
      rw [map_mul, map_inv]
      by_cases o : l ∈ g.T
      · have := QuotientGroup.eq.1 (congrArg Subtype.val (congrFun v ⟨l, o⟩))
        rwa [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
      · exact submonoidBound_4 g l (mul_mem (inv_mem (b.2.2.2.2.1 l o)) (p.2.2.2.1 l o))⟩
  refine ⟨j, U, y, d, a1, a2, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  choose s s1 s2 using hq.2
  choose ζ z1Impl z2Impl u u1 primrecGtUnpair using fun l => v3 l _ (s1 l)
  obtain ⟨p, p1, p2⟩ := degreeEqPow D g.pos.1 g.T (fun l => if l ∈ g.T then u l else 1) (M * M ^ 2) (by positivity)
    (fun l h => by rw [ite_eq_left h]; exact u1 l) fun l h => ite_eq_right h
  have mulSumProdUnivTwo := (detIff m).2 (detIffPos g hq)
  have t := fun l => mulMemSubmonoid_2 m (subMembershipMvPolynomialMem hq.1 _) (mulSumProdUnivTwo l) (p2 l)
  have t0 : ∀ l ∉ g.T, existsCastSubmatrix l.1 (q⁻¹ * (p * q)) ∈ submonoidInProof_2 D M l := fun l h => by
    convert t l using 1
    rw [ite_eq_right h, map_mul, map_mul, map_inv]; group
  have t1 : ∀ l ∈ g.T, (ζ l)⁻¹ * existsCastSubmatrix l.1 (p * q) ∈ subgroupInProof_7 D.L l := fun l h => by
    convert mul_mem (primrecGtUnpair l) ((g.lo l).subMembership.1 (mul_mem (s2 l) (submonoidBound_4 g l (t l)))) using 1
    rw [ite_eq_left h, map_mul]; group
  have r1 := mul_mem p1 hq.1
  generalize p * q = ρ at t0 t1 r1
  have cjImpl : ∀ (l : PrImpl) a, existsCastSubmatrix l a * ζ l = ζ l * existsCastSubmatrix l a →
      existsCastSubmatrix l (ρ⁻¹ * a * ρ) = ((ζ l)⁻¹ * existsCastSubmatrix l ρ)⁻¹ * existsCastSubmatrix l a * ((ζ l)⁻¹ * existsCastSubmatrix l ρ) := fun l a e => by
    rw [map_mul, map_mul, map_inv, _root_.mul_inv_rev, inv_inv, mul_assoc _ (ζ l), ← e]; group
  have t2 : ∀ a ∈ [δ, w], (∀ l : PrImpl, existsCastSubmatrix l a * ζ l = ζ l * existsCastSubmatrix l a) → (ρ⁻¹ * a * ρ ∈ Q D ∧ MvPolynomialIsHomogeneousCondition_2 N (ρ⁻¹ * a * ρ).1) ∧
      aevalIff_2 (ρ⁻¹ * a * ρ).1 (aevalIff_2 ρ⁻¹.1 x) = aevalIff_2 ρ⁻¹.1 x := fun a b e => ⟨⟨mul_mem (mul_mem (inv_mem r1) (mulIdentity_9 a b).1) r1,
    detIffCard (mulIdentity_9 a b).2.1 fun l => if h : l ∈ g.T then ⟨_, submonoidMemUnitsIff (t1 l h), cjImpl l a (e l)⟩ else ⟨existsCastSubmatrix l ρ, by
      simpa [n1 l h] using cardInProof_3 (mulSumProdUnivTwo l) (submonoidMemUnitsIff (t0 l h)) (by positivity) one_pos.le, by rw [map_mul, map_mul, map_inv]⟩⟩, by
    rw [← aevalIffIdentity, Units.val_mul, Units.mul_inv_cancel_right, Units.val_mul, aevalIffIdentity, (mulIdentity_9 a b).2.2]⟩
  have e1 := fun l => (mulIff_2.1 (z1Impl l).2).1
  have e2 := fun l => (mulIff_2.1 (z1Impl l).2).2
  refine a3 _ ⟨(ρ⁻¹ * δ * ρ, ρ⁻¹ * w * ρ), ρ⁻¹ * q, ⟨mul_mem (inv_mem r1) hq.1, fun o => d1 (by simpa [mul_assoc, inv_mul_eq_one] using o),
    List.forall_mem_cons.2 ⟨(t2 _ (by simp) e1).1, List.forall_mem_singleton.2 (t2 _ (by simp) e2).1⟩,
    fun l h => by simpa using inv_mem (t0 l h), fun l => ⟨_, t1 l l.2, cjImpl _ _ (e1 l), cjImpl _ _ (e2 l), ?_⟩⟩, _, aevalIffMembership_2 (inv_mem r1) hx,
    (t2 _ (by simp) e1).2, (t2 _ (by simp) e2).2, by rw [← aevalIffIdentity, ← Units.val_mul]; congr 2; group⟩
  convert z2Impl l using 1
  refine (QuotientGroup.eq.2 ?_).symm
  convert s2 l using 1
  rw [map_mul, map_inv]; group
end PureShimura.AdicIndexBounds.NormNatCastEqOneIffPadicTheory

import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.MvPolynomialDistinct
import P.EffectiveAbelianVarieties.EtaleCoordinates.ArithmeticAction
import P.EffectiveAbelianVarieties.AnalyticCones.NDistinct
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.Inj
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AddMonoidHomMk
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ExistsDotProduct
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.FramePlaceDimDimData
open AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero

theorem aevalEqU {K M : snocLast} {A : OverSpecGrpGaloisData K} {e : Q →+* ℂ} {ε : ℚ → Q} {g : ℕ} {X : Ab M e ε (Fin g)} {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} (h : KerIsOfFinAddOrderRangeKerData A X π)
    (σ : DualCondition K) (f : ∀ P : AllData.MatrixMvPolynomialMatrixZeroLocus A, 4 • P = 0 → σ • P = P) (u : ThetaConstants.repEqZero.subalgebraEnd_2 X.Ω) (hu : ∀ a, π a = 0 → π (u.1 a) = 0) {a a' : ZmultiplesCarrier (Fin g)}
    (r : σ • π a = π a') : σ • π (u.1 a) = π (u.1 a') := by
  obtain ⟨α, fin, act⟩ := h.arithmeticActionImpl
  let O : AddSubgroup (ThetaConstants.repEqZero.subalgebraEnd_2 X.Ω) :=
    { carrier := {u | ∀ a, π a = 0 → π (u.1 a) = 0}
      add_mem' := fun {x y} p q a z => by
        show π (x.1 a + y.1 a) = 0
        rw [map_add, p a z, q a z, add_zero]
      zero_mem' := fun _ _ => map_zero π
      neg_mem' := fun {x} p a z => by
        show π (-(x.1 a)) = 0
        rw [map_neg, p a z, neg_zero] }
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (⟨α σ, σ, rfl⟩ : α.range))
  have hn' : α σ ^ n = 1 := congrArg Subtype.val hn
  have key : α σ u = u := by
    refine castRingHomIdentity (O := O) (fun x p => ?_) (fun x p => ?_) n n0.ne' (AddMonoidHom.mk' (α σ) (map_add _)) (fun x p => ?_) (fun x => ?_) u hu
    · have : (2 : ℚ) • x = 0 := by
        rw [← p, two_smul, two_nsmul]
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    · have k : ∀ b, π b = 0 → x.1 b = 0 := fun b z => by
        have q : ∀ k : ℕ, ∃ l : (Fin g → ℤ) × (Fin g → ℤ), x.1 b = 2 ^ k • ((fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) : ZmultiplesCarrier (Fin g)) := fun k => by
          obtain ⟨y, m, rfl⟩ := p k
          obtain ⟨l, e⟩ := ChartsAndUniformization.PadicAlgClRingAutTheory.isIntegralIff_2.1 (h.ker.1 (m b z))
          exact ⟨l, by rw [← e]; rfl⟩
        exact Prod.ext (funext fun i => mvPolynomialDistinct_6 fun k => (q k).elim fun l e => ⟨l.1 i, congrArg (·.1 i) e⟩)
          (funext fun i => mvPolynomialDistinct_6 fun k => (q k).elim fun l e => ⟨l.2 i, congrArg (·.2 i) e⟩)
      refine Subtype.ext (LinearMap.ext fun b => ?_)
      obtain ⟨m, m0, z⟩ := nDistinct h b
      have := k (m • b) ((map_nsmul _ _ _).trans z)
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at this
      exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 m0)
    · refine ⟨(4 : ℚ)⁻¹ • (α σ x - x), fun b z => ?_, ?_⟩
      · have e4 : 4 • (4 : ℚ)⁻¹ • b = b := by
          rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
          norm_num
        have q := act σ x p _ _ (f (π ((4 : ℚ)⁻¹ • b)) (by rw [← map_nsmul, e4, z]))
        rw [f _ (by rw [← map_nsmul, ← map_nsmul, e4, p b z])] at q
        show π ((4 : ℚ)⁻¹ • ((α σ x).1 b - x.1 b)) = 0
        rw [smul_sub, ← map_smul, ← map_smul, map_sub, ← q, sub_self]
      · show α σ x = _
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
        norm_num
    · show (α σ)^[n] x = x
      rw [← AlgEquiv.coe_pow, hn']
      rfl
  have := act σ u hu a a' r
  rwa [key] at this

theorem mapsToIdentity (pts : FamIsAlgClosedCondition) (canonicalHeights_24 : RangeAddSubmonoidCondition) {h : ℕ} {e : Q →+* ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {c : ℂ} {ε : ℚ → Q} {θ : ZmultiplesCarrier (Fin h) → Q} (minpolyIdentity : AlgebraicNumbersMatrixIntermediate e W c ε θ)
    {a b : ZmultiplesCarrier (Fin h)} (l : a - b ∈ submoduleInProof_19 _) : IdealIndRenameBindData (subIffIdeal 4 ε θ a) (subIffIdeal 4 ε θ b) := by
  obtain ⟨-, T, _, x, τ, ρ, p⟩ := pts h e W c ε θ minpolyIdentity
  obtain ⟨-, q, -⟩ := canonicalHeights_24 h e W c ε θ minpolyIdentity T x τ ρ p
  have t : τ a = τ b := sub_eq_zero.1 ((map_sub τ a b).symm.trans (p.inj (((p.tor _).trans
    ((QuotientAddGroup.eq_zero_iff _).2 (addSubgroupIffSubmodule.2 l))).trans (map_zero ρ).symm)))
  obtain ⟨s, s0, u⟩ := q a
  obtain ⟨s', s1, v⟩ := q b
  refine ⟨s / s', div_ne_zero s0 s1, ?_⟩
  rw [u, v, t, smul_smul, div_mul_cancel₀ _ s1]

end CanonicalHeights.P.FramePlaceDimDimData

open AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero CanonicalHeights.P.FramePlaceDimDimData in
theorem CanonicalHeights.P.distIdentity_6 (pts : CanonicalHeights.FamIsAlgClosedCondition) (canonicalHeights_24 : CanonicalHeights.RangeAddSubmonoidCondition) (canonicalHeights_16 : CanonicalHeights.SubringSubmoduleCondition_4) : CanonicalHeights.IsAlgClosedCharZeroCondition_4 := by
  intro K _ A m c s ψ hψ γ a a' r
  have analyticAtInProof : (s.l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 s.un.iso.ne
  obtain ⟨b, rfl⟩ : ∃ b, a = s.l • b := ⟨(s.l : ℚ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ analyticAtInProof]⟩
  obtain ⟨b', r'⟩ := s.un.factorialBoundIdentity.existsFullIsOfFinAddOrderIffNsmulEq (CanonicalHeights.overSpec s.le γ) b
  have k1Impl : ψ (a' - s.l • b') ∈ submoduleInProof_19 _ := hψ.2 _ (by rw [map_sub, map_nsmul, ← r, ← r', map_nsmul, smul_comm, sub_self])
  obtain ⟨N, inlInr_2, z⟩ := nDistinct s.un.factorialBoundIdentity (s.l • b)
  have k2Impl : N • ψ (s.l • b) ∈ submoduleInProof_19 _ := map_nsmul ψ N _ ▸ hψ.2 _ ((map_nsmul _ _ _).trans z)
  obtain ⟨U, u1, primrecGtUnpair, wittVector⟩ := s.law γ N inlInr_2
  rw [(canonicalHeights_16 _ _ _ _ _ _ s.minpolyIdentity s.k fun t n n0 => (s.law t n n0).imp fun _ q => ⟨q.1, q.2.1, trivial⟩).2 γ N U _ inlInr_2 u1 primrecGtUnpair k2Impl]
  refine mapsToIdentity pts canonicalHeights_24 s.minpolyIdentity ?_
  have k3 : ψ (s.l • b') - U (ψ (s.l • b)) ∈ submoduleInProof_19 _ := s.un.low _ fun i => by
    have q := aevalEqU s.un.factorialBoundIdentity (CanonicalHeights.overSpec s.le γ) (fun P p => s.fix γ P (by rw [show 8 = 4 * 2 from rfl, mul_nsmul, p, smul_zero]))
      ⟨s.l • (s.φ i ∘ₗ ψ), nsmul_mem ((subalgebraEndIff s.X.minpolyIdentity.sg).2 (linearMapCompApply hψ.1 (s.un.iso.lin i))) _⟩ (fun x p => s.un.up _ (hψ.2 x p) i) r'
    rw [map_sub, map_sub, ← wittVector _ k2Impl i, map_nsmul ψ, map_nsmul ψ, map_nsmul (s.φ i), map_nsmul (s.φ i)]
    exact sub_eq_zero.2 q.symm
  have := add_mem k1Impl k3
  rwa [map_sub, sub_add_sub_cancel] at this

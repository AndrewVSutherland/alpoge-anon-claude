import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas3
import P.EffectiveAbelianVarieties.EtaleCoordinates.ProjectiveVarietiesCondition
import P.EffectiveAbelianVarieties.EtaleCoordinates.CommuteCondition
import P.EffectiveAbelianVarieties.EtaleCoordinates.RangeGt
import P.EffectiveAbelianVarieties.AnalyticCones.MatrixAdjSymConstrData
import P.EffectiveAbelianVarieties.EtaleCoordinates.Hat
import P.EffectiveAbelianVarieties.EtaleCoordinates.VanishingIdealIff
import P.EffectiveAbelianVarieties.EtaleCoordinates.IsAlgebraic
import P.EffectiveAbelianVarieties.EtaleCoordinates.FullAddSubgroup

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module
noncomputable section
namespace ThetaConstants.repEqZero

variable {K M : snocLast} {A B C : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A}

def subalgebraEnd_2 (Ω : Matrix (Fin g) (Fin g) ℂ) : Subalgebra ℚ (End ℚ (ZmultiplesCarrier (Fin g))) :=
  Subalgebra.centralizer ℚ {y | CommuteCondition Ω y}

theorem subalgebraEndIff {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) {u} : u ∈ subalgebraEnd_2 Ω ↔ ProjectiveVarietiesCondition_3 Ω u := by
  exact ⟨fun k => linearMapCongrFun h fun y c => (k y c).symm, fun k y c => (c u k).symm⟩

theorem KerIsOfFinAddOrderRangeKerData.valuationStrictBound_2 (h : KerIsOfFinAddOrderRangeKerData A X π) {G : AddSubgroup (AllData.MatrixMvPolynomialMatrixZeroLocus A)} [Finite G] : JzImpl.LtImpl (G.comap π) := by
  obtain ⟨k, m, m₀, l⟩ := h.ker
  refine ⟨?_, fun a => ?_⟩
  · obtain ⟨-, b, -, hb⟩ := reprEqZ (n := Fin g)
    have c : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    refine (Submodule.fg_iff_addSubgroup_fg (AddSubgroup.toIntSubmodule (G.comap π))).1
      ((Submodule.fg_span (Set.finite_range fun i => (Nat.card G : ℚ)⁻¹ • b i)).of_le fun a p => ?_)
    choose z hz using hb (Nat.card G • a) (k (by
      rw [AddMonoidHom.mem_ker, map_nsmul]
      exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨π a, p⟩ : G)))))
    rw [← inv_smul_smul₀ c a, Nat.cast_smul_eq_nsmul, ← b.sum_repr (_ • a), Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [hz, smul_comm, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨n, n₀, q⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    refine ⟨n * m, mul_ne_zero n₀ m₀, ?_⟩
    rw [AddSubgroup.mem_comap, mul_nsmul, l _ q]
    exact zero_mem G

def UCondition (π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A) (σ : DualCondition K) (u u' : End ℚ (ZmultiplesCarrier (Fin g))) (N : ℕ) : Prop :=
  ∀ a a', σ • π a = π a' → σ • π (N • u a) = π (N • u' a')

section
variable {σ τ : DualCondition K} {u u' u'' v v' : End ℚ (ZmultiplesCarrier (Fin g))} {N N' : ℕ}

theorem UCondition.left (h : UCondition π σ u u' N) (n : ℕ) : UCondition π σ u u' (N * n) := fun a a' e => by
  rw [mul_nsmul, mul_nsmul, map_nsmul, map_nsmul π n, smul_comm, h a a' e]

theorem UCondition.right (h : UCondition π σ u u' N) (n : ℕ) : UCondition π σ u u' (n * N) := mul_comm N n ▸ h.left n

theorem UCondition.add (h : UCondition π σ u u' N) (k : UCondition π σ v v' N) : UCondition π σ (u + v) (u' + v') N := fun a a' e => by
  simp only [LinearMap.add_apply, map_add, smul_add, h a a' e, k a a' e]

theorem UCondition.mul (h : UCondition π σ u u' N) (k : UCondition π σ v v' N') : UCondition π σ (u * v) (u' * v') (N' * N) :=
  fun a a' e => by simpa only [End.mul_apply, mul_nsmul, map_nsmul u, map_nsmul u'] using h _ _ (k a a' e)

theorem KerIsOfFinAddOrderRangeKerData.existsFullIsOfFinAddOrderIffNsmulEq (h : KerIsOfFinAddOrderRangeKerData A X π) (σ : DualCondition K) (a : ZmultiplesCarrier (Fin g)) : ∃ a', σ • π a = π a' := by
  obtain ⟨m, m₀, k⟩ := (h.valuationStrictBound_2 (G := ⊥)).full a
  refine (h.gEqInl _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀.bot_lt, ?_⟩)).imp fun _ => Eq.symm
  rw [smul_comm, ← map_nsmul, show π (m • a) = 0 from k, smul_zero]

theorem KerIsOfFinAddOrderRangeKerData.uInProof (h : KerIsOfFinAddOrderRangeKerData A X π) (p : UCondition π σ u u' N) (q : UCondition π τ u' u'' N) : UCondition π (τ * σ) u u'' N :=
  fun a a' e => by
    obtain ⟨b, f⟩ := h.existsFullIsOfFinAddOrderIffNsmulEq σ a
    rw [mul_smul, p a b f, q b a' (by rw [← f, ← mul_smul, e])]

theorem KerIsOfFinAddOrderRangeKerData.uIdentity_8 (h : KerIsOfFinAddOrderRangeKerData A X π) (n : N ≠ 0) (n' : N' ≠ 0) (p : UCondition π σ u u' N) (q : UCondition π σ u u'' N') :
    u' = u'' := by
  have k (a) : (N * N') • (u' - u'') a ∈ submoduleInProof_19 (Fin g) := h.ker.1 (by
    obtain ⟨b, f⟩ := h.existsFullIsOfFinAddOrderIffNsmulEq σ⁻¹ a
    have f : σ • π b = π a := by rw [← f, smul_inv_smul]
    rw [AddMonoidHom.mem_ker, LinearMap.sub_apply, nsmul_sub, map_sub, ← p.left N' b a f, q.right N b a f,
      sub_self])
  obtain ⟨-, b, -, hb⟩ := reprEqZ (n := Fin g)
  refine sub_eq_zero.1 (LinearMap.ext fun a => b.ext_elem fun i => by_contra fun z => ?_)
  rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply] at z
  obtain ⟨w, e⟩ := hb _ (k ((2 * (N * N' : ℕ) * b.repr ((u' - u'') a) i : ℚ)⁻¹ • a)) i
  have c : ((N * N' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero n n')
  rw [map_nsmul, map_smul (u' - u''), map_smul b.repr, Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul] at e
  have : (2 * w : ℚ) = 1 := by
    rw [← e]
    field_simp
  have : 2 * w = 1 := by exact_mod_cast this
  omega

theorem KerIsOfFinAddOrderRangeKerData.valueEqZero_1009 (h : KerIsOfFinAddOrderRangeKerData A X π) (u : End ℚ (ZmultiplesCarrier (Fin g))) : ∃ N : ℕ, N ≠ 0 ∧ ∀ a, π a = 0 → π (N • u a) = 0 := by
  obtain ⟨k, m, m₀, l⟩ := h.ker
  obtain ⟨n, n₀, q⟩ := finitePlaceEqAlgebraMap u
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a e => by rw [mul_nsmul, l _ (q a (k e))]⟩

theorem KerIsOfFinAddOrderRangeKerData.subalgebraEndIdentity_3 (h : KerIsOfFinAddOrderRangeKerData A X π) (l : u ∈ subalgebraEnd_2 X.Ω) (n : N ≠ 0) (k : ∀ a, π a = 0 → π (N • u a) = 0) :
    (∀ σ, ∃ u' ∈ subalgebraEnd_2 X.Ω, UCondition π σ u u' N) ∧ ∃ S : Finset AlgebraicNumbers, ∀ σ : DualCondition K, (∀ z ∈ S, σ.1 z = z) →
      UCondition π σ u u N := by
  obtain ⟨φ, p, q⟩ := h.vanishingIdealIff h (ψ := N • u) ((subalgebraEndIff X.minpolyIdentity.sg).1 (nsmul_mem l N)) k
  refine ⟨fun σ => ?_, (MvPolynomialCondition_2.existsAlgebraicNumbers_2 p).imp fun S r σ f a a' e => ?_⟩
  · obtain ⟨ψ, r, t⟩ := h.natDegreeNeEval h (MvPolynomialCondition_2.distribSMulToAddMonoidHom p σ)
    refine ⟨(N : ℚ)⁻¹ • ψ, (subalgebraEnd_2 X.Ω).smul_mem ((subalgebraEndIff X.minpolyIdentity.sg).2 r) _, fun a a' e => ?_⟩
    rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ N (_ • _), smul_inv_smul₀ (Nat.cast_ne_zero.2 n), ← t,
      ← e]
    change _ = σ • φ (σ⁻¹ • σ • π a)
    rw [inv_smul_smul, q]
    rfl
  · change σ • π ((N • u) a) = π ((N • u) a')
    rw [← q, ← q, ← e, r σ f]

end

theorem KerIsOfFinAddOrderRangeKerData.arithmeticActionImpl (h : KerIsOfFinAddOrderRangeKerData A X π) : ∃ α : DualCondition K →* (subalgebraEnd_2 X.Ω ≃ₐ[ℚ] subalgebraEnd_2 X.Ω), Finite α.range ∧
    ∀ σ (u : subalgebraEnd_2 X.Ω), (∀ a, π a = 0 → π (u.1 a) = 0) →
      ∀ a a', σ • π a = π a' → σ • π (u.1 a) = π ((α σ u).1 a') := by
  choose N n k using fun u : subalgebraEnd_2 X.Ω => h.valueEqZero_1009 u.1
  choose f m r using fun σ (u : subalgebraEnd_2 X.Ω) => (h.subalgebraEndIdentity_3 u.2 (n u) (k u)).1 σ
  have eq {σ} {u u' : subalgebraEnd_2 X.Ω} {N'} (n' : N' ≠ 0) (p : UCondition π σ u.1 u'.1 N') : (⟨f σ u, m σ u⟩ : subalgebraEnd_2 X.Ω) = u' :=
    Subtype.ext (h.uIdentity_8 (n u) n' (r σ u) p)
  let F (σ) : subalgebraEnd_2 X.Ω →+* subalgebraEnd_2 X.Ω :=
    { toFun := fun u => ⟨f σ u, m σ u⟩
      map_one' := eq one_ne_zero fun a a' e => by simpa using e
      map_zero' := eq one_ne_zero fun a a' _ => by simp
      map_mul' := fun u v => eq (mul_ne_zero (n v) (n u)) ((r σ u).mul (r σ v))
      map_add' := fun u v => eq (mul_ne_zero (n u) (n v)) (((r σ u).left _).add ((r σ v).right _)) }
  let F' : DualCondition K →* subalgebraEnd_2 X.Ω →ₐ[ℚ] subalgebraEnd_2 X.Ω :=
    { toFun := fun σ => (F σ).toRatAlgHom
      map_one' := AlgHom.ext fun u => eq (n u) fun a a' e => by
        have := k u (a - a') (by rw [map_sub, ← e, one_smul, sub_self])
        rwa [map_sub, nsmul_sub, map_sub, sub_eq_zero, ← one_smul (DualCondition K) (π _)] at this
      map_mul' := fun σ τ => AlgHom.ext fun u => eq (mul_ne_zero (n u) (n (F τ u)))
        (h.uInProof ((r τ u).left _) ((r σ (F τ u)).right _)) }
  let α := (AlgEquiv.algHomUnitsEquiv ℚ (subalgebraEnd_2 X.Ω)).toMonoidHom.comp F'.toHomUnits
  refine ⟨α, ?_, fun σ u i a a' e => ?_⟩
  · classical
    let b := Module.finBasis ℚ (subalgebraEnd_2 X.Ω)
    choose S hS using fun i => (h.subalgebraEndIdentity_3 (b i).2 (n _) (k _)).2
    let T := Finset.univ.biUnion S
    let ρ (σ : DualCondition K) (z : T) : AlgebraicNumbers := σ.1 z
    have finiteTypeEqSpec : Function.FactorsThrough α ρ := fun σ τ e => by
      rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
      refine AlgEquiv.toLinearMap_injective (b.ext fun i => eq (n _) (hS i _ fun z p => ?_))
      exact σ.1.symm_apply_eq.2 (congrFun e ⟨z, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, p⟩⟩).symm
    refine (((Set.Finite.pi' fun z : T => subringMvPolynomial_2.W.elimInProof_16.rangeGt_6 (K := K) z).image (Function.extend ρ α 1)).subset ?_).to_subtype
    rintro _ ⟨σ, rfl⟩
    exact ⟨ρ σ, fun z => ⟨σ, rfl⟩, finiteTypeEqSpec.extend_apply _ σ⟩
  · obtain ⟨u', p, q⟩ := (h.subalgebraEndIdentity_3 (N := 1) u.2 one_ne_zero (by simpa using i)).1 σ
    rw [show α σ u = ⟨u', p⟩ from eq one_ne_zero q]
    simpa using q a a' e

end ThetaConstants.repEqZero

end

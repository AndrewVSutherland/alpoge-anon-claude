import P.ShafarevichVarieties.CompactComplexManifolds.EtaleCoordinates

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge
namespace hMap_83
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : NormedAddCommGroupNormedSpaceCond n V} {Z : submonoidInProof_2 n} {K : ModelInProof G Z}
  {X Y : K.S →L[ℂ] K.S} {a b : Z.M → V →L[ℂ] V}

theorem mul (h : K.SubmoduleCondition_5 X a) (h' : K.SubmoduleCondition_5 Y b) : K.SubmoduleCondition_5 (X * Y) fun x => a x * b x := fun s x =>
  (h _ x).trans (congrArg (a x) (h' s x))
theorem intermediateFieldGt (h : K.SubmoduleCondition_5 X a) (h' : K.SubmoduleCondition_5 Y b) : K.SubmoduleCondition_5 (X - Y) fun x => a x - b x := fun s x => by
  rw [ContinuousLinearMap.sub_apply, map_sub, Pi.sub_apply, h, h']; rfl
theorem smul (c : ℂ) (h : K.SubmoduleCondition_5 X a) : K.SubmoduleCondition_5 (c • X) fun x => c • a x := fun s x => by
  rw [ContinuousLinearMap.smul_apply, map_smul, Pi.smul_apply, h]; rfl
theorem aevalIff : K.SubmoduleCondition_5 0 fun _ => 0 := fun s x => by simp
theorem pow (h : K.SubmoduleCondition_5 X a) (m : ℕ) : K.SubmoduleCondition_5 (X ^ m) fun x => a x ^ m := by
  induction m with
  | zero => exact fun s x => by simp
  | succ m ih => simpa only [pow_succ] using mul ih h
theorem toPIdentity (h : K.SubmoduleCondition_5 X a) (h' : K.SubmoduleCondition_5 Y b) (e : ∀ x, a x = b x) : X = Y :=
  ContinuousLinearMap.ext fun s => K.inj (funext fun x => by rw [h, h', e])
theorem aevalEqZero_2 [FiniteDimensional ℂ V] {T : V →L[ℂ] V} (h : IsNilpotent T) : T ^ Module.finrank ℂ V = 0 := by
  obtain ⟨m, hm⟩ := h
  ext v
  have h1 : ∀ k : ℕ, ((T : Module.End ℂ V) ^ k) v = (T ^ k) v := fun k => by
    rw [Module.End.pow_apply, ContinuousLinearMap.coe_pow']; rfl
  have := Module.End.ker_pow_le_ker_pow_finrank (T : Module.End ℂ V) m (show v ∈ _ by rw [LinearMap.mem_ker, h1, hm]; rfl)
  rwa [LinearMap.mem_ker, h1] at this
theorem fderivEqEq {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.contDiffAtInProof_3 f y = G.contDiffAtInProof_3 f' y := by
  simp only [NormedAddCommGroupNormedSpaceCond.contDiffAtInProof_3, primrecGtEncode, h.fderiv_eq]
theorem unfoldFderivEqEq {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.linearEquivOfLinearMap f y = G.linearEquivOfLinearMap f' y := by
  simp only [NormedAddCommGroupNormedSpaceCond.linearEquivOfLinearMap, isPullbackSpec, h.fderiv_eq]
theorem fderivEqEq_2 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.contDiffAtInProof f y = G.contDiffAtInProof f' y := by
  rw [NormedAddCommGroupNormedSpaceCond.contDiffAtInProof, fderivEqEq h, unfoldFderivEqEq h]; rfl
theorem repIdentity_20 (s s' : K.S) (c : EtaleCoordinates n Z.M) (y : E n) : G.rep (K.ι (s - s')) c y = G.rep (K.ι s) c y - G.rep (K.ι s') c y := by
  simp only [NormedAddCommGroupNormedSpaceCond.rep, map_sub, Pi.sub_apply]

theorem sMemEval [FiniteDimensional ℂ V] (MvPolynomialIdealCondition : SingleCondition) (subgroupInProof_6 : PosDefCommuteCondition) (AddValuationCondition : PosDefCommuteCondition_2) (E1Impl : ContDiffAtCondition_2)
    (hN : K.SubmoduleCondition_5 K.P.N fun _ => G.N) (hh : K.SubmoduleCondition_5 K.P.h fun _ => G.h) (hL : K.SubmoduleCondition_5 K.P.L fun x => G.L (Z.g x))
    (hΛ : K.SubmoduleCondition_5 K.P.Λ fun x => G.Λ (Z.g x)) (hgr : AevalLagrangeCondition K.P.n K.P.T) (hst : ∀ u v, K.P.Q (K.d u) v = -K.P.Q u (K.d v))
    (hloc : ∀ x, ∃ c : EtaleCoordinates n Z.M, (∀ s s', G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x) → K.ι s x = K.ι s' x) ∧
      (∀ᶠ y in 𝓝 (c x), ∀ s, ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y ∧ G.rep (K.ι (K.d s)) c y = G.contDiffAtInProof (G.rep (K.ι s) c) y ∧
        G.rep (K.ι (K.P.N s)) c y = G.N (G.rep (K.ι s) c y) ∧ G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) ∧
        G.rep (K.ι (K.P.L s)) c y = G.L (pullToP Z.g c y) (G.rep (K.ι s) c y)) ∧
      ∀ f : E n → V, ContDiffAt ℝ ∞ f (c x) →
        G.contDiffAtInProof (fun z => G.L (pullToP Z.g c z) (f z)) (c x) = G.L (pullToP Z.g c (c x)) (G.contDiffAtInProof f (c x))) : K.P.CommuteSubmoduleCompletionData := by
  have logLeMul := fun x => subgroupInProof_6 n V G (Z.g x) (Z.pos x)
  have addBound_3 := fun x => AddValuationCondition n V G (Z.g x) (Z.pos x)
  have hPowEqDvdPowSelf_2 : G.ContDiffAtCondition_4 G.N G.N := (MvPolynomialIdealCondition n V G).2.2.2.2.2.2.2.1
  refine ⟨⟨toPIdentity (intermediateFieldGt (mul hL hΛ) (mul hΛ hL)) hh fun x => (logLeMul x).1.hMulEqH,
      toPIdentity (intermediateFieldGt (mul hh hL) (mul hL hh)) (smul _ hL) fun x => (logLeMul x).1.hL,
      toPIdentity (intermediateFieldGt (mul hh hΛ) (mul hΛ hh)) (smul _ hΛ) fun x => (logLeMul x).1.hΛ,
      _, toPIdentity (pow hΛ _) aevalIff fun x => aevalEqZero_2 (logLeMul x).1.nil⟩,
    toPIdentity (mul hN hL) (mul hL hN) fun x => (logLeMul x).2.1, toPIdentity (mul hN hΛ) (mul hΛ hN) fun x => (logLeMul x).2.2.1, hgr,
    fun u v => ?_, fun u v => ?_, ?_, ?_, ?_, ?_, hst⟩
  · change ⟪K.P.N u, v⟫_ℂ = ⟪u, K.P.N v⟫_ℂ
    rw [K.inner, K.inner]
    refine congrArg _ (funext fun x => ?_)
    rw [hN, hN, hPowEqDvdPowSelf_2]
    exact congrArg (fun w => G.q _ w / _) (DFunLike.congr_fun (addBound_3 x).2.2.2.2.eq _)
  · change ⟪K.P.L u, v⟫_ℂ = ⟪u, K.P.Λ v⟫_ℂ
    rw [K.inner, K.inner]
    refine congrArg _ (funext fun x => ?_)
    rw [hL, hΛ, (logLeMul x).2.2.2.2.1]
    exact congrArg (fun w => G.q _ w / _) (DFunLike.congr_fun (addBound_3 x).2.2.2.1 _).symm
  all_goals
    refine LinearMap.ext fun s => K.inj (funext fun x => ?_)
    obtain ⟨c, h1, h2, h3⟩ := hloc x
    have h0 := h2.self_of_nhds
    have e1 := E1Impl n V G _ _ (h0 s).1
    refine h1 _ _ ?_
  · change G.rep (K.ι (K.d (K.d s))) c (c x) = G.rep (K.ι 0) c (c x)
    rw [(h0 _).2.1, fderivEqEq_2 (h2.mono fun y hy => (hy s).2.1), e1.2.2.1]
    simp [NormedAddCommGroupNormedSpaceCond.rep]
  · change G.rep (K.ι (K.P.L (K.d s))) c (c x) = G.rep (K.ι (K.d (K.P.L s))) c (c x)
    rw [(h0 _).2.2.2.2, (h0 _).2.1, (h0 _).2.1, fderivEqEq_2 (h2.mono fun y hy => (hy s).2.2.2.2), h3 _ (h0 s).1]
  · change G.rep (K.ι (K.P.h (K.d s) - K.d (K.P.h s))) c (c x) = G.rep (K.ι ((1 : ℂ) • K.d s)) c (c x)
    rw [one_smul, repIdentity_20, (h0 _).2.2.2.1, (h0 _).2.1, (h0 _).2.1, fderivEqEq_2 (h2.mono fun y hy => (hy s).2.2.2.1)]
    exact e1.2.2.2.2.2.2.2.1
  · have hc : ∀ r, G.rep (K.ι (K.P.supportEqUpdate r)) c (c x) = G.contDiffAtInProof_3 (G.rep (K.ι r) c) (c x) - G.linearEquivOfLinearMap (G.rep (K.ι r) c) (c x) := fun r => by
      change G.rep (K.ι (K.P.N (K.d r) - K.d (K.P.N r))) c (c x) = _
      rw [repIdentity_20, (h0 _).2.2.1, (h0 _).2.1, (h0 _).2.1, fderivEqEq_2 (h2.mono fun y hy => (hy r).2.2.1)]
      exact (E1Impl n V G _ _ (h0 r).1).2.2.2.2.1
    change G.rep (K.ι (K.P.N (K.P.supportEqUpdate s) - K.P.supportEqUpdate (K.P.N s))) c (c x) = G.rep (K.ι (K.d s)) c (c x)
    have hn := h2.mono fun y hy => (hy s).2.2.1
    rw [repIdentity_20, (h0 _).2.2.1, hc, hc, fderivEqEq hn, unfoldFderivEqEq hn, (h0 _).2.1, map_sub, sub_sub_sub_comm, e1.2.2.2.2.2.1,
      e1.2.2.2.2.2.2.1, sub_neg_eq_add]
    rfl
end hMap_83
end ProjectiveVarieties.Hodge

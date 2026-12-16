import P.MixedShimuraVarieties.JacobiForms.DiagonalLinearMapSpanUnion

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open Matrix Complex SiegelModularVarieties
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r n : ℕ}

namespace U
def submoduleLie_3 (𝔥 : Lie g) (B : Submodule ℚ (idealMvPowerSeries_2 g → ℚ)) (L : Submodule ℚ (Fin n → ℚ)) : Set (Pt (g + (n + 1))) :=
  {T | ∃ τ ∈ existsSurjectiveMapRingHom 𝔥, ∃ v ∈ submoduleInProof_88 ℝ (B : Set (idealMvPowerSeries_2 g → ℚ)), ∃ w ∈ submoduleInProof_88 ℂ (L : Set (Fin n → ℚ)), ∃ a,
    T = mvPolynomialEqAeval τ (comapIffValuation n v) (ringHomEqSupport a w)}
def submoduleInProof_39 (𝔥 : Lie g) (B : Submodule ℚ (idealMvPowerSeries_2 g → ℚ)) (v₀ : idealMvPowerSeries_2 g → ℚ) (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ) :
    Set (Pt (g + (n + 1))) :=
  {T | ∃ τ ∈ existsSurjectiveMapRingHom 𝔥, ∃ v ∈ submoduleInProof_88 ℝ (B : Set (idealMvPowerSeries_2 g → ℚ)), ∃ w ∈ submoduleInProof_88 ℂ (L : Set (Fin n → ℚ)), ∃ a,
    T = mvPolynomialEqAeval τ (comapIffValuation n fun i => (v₀ i : ℝ) + v i) (ringHomEqSupport a fun j => (w₀ j : ℂ) + w j)}
abbrev lieInProof (𝔥 : Lie g) (B : Submodule ℚ (idealMvPowerSeries_2 g → ℚ)) (L : Submodule ℚ (Fin n → ℚ)) : Lie (g + (n + 1)) :=
  mk true 𝔥 (B.map (matrixInProof_582 ℚ (idealMvPowerSeries_2 g) n)) (subInProof_13 L)
theorem submoduleSubmoduleIff_8 {𝔪 : Lie (g + r)} {T₀ : Pt (g + r)} (h : IntegralIdentityLogCondition 𝔪 T₀) (T : Pt (g + r)) : T ∈ submoduleSubmodule 𝔪 T₀ ↔ IntegralIdentityLogCondition 𝔪 T :=
  ⟨fun a => ⟨a.1, h.2.1, by simpa using add_mem a.2 h.2.2⟩, fun a => ⟨a.1, sub_mem a.2.2 h.2.2⟩⟩
theorem arithmeticMem (l1 : coefficientNormImpl) {𝔥 : Lie g} {τ : Pt g} : τ ∈ existsSurjectiveMapRingHom 𝔥 ↔ τ ∈ pNeEval g ∧ ofRealIdentity τ ∈ submoduleInProof_2 𝔥 :=
  and_congr_right fun h => ⟨fun ⟨J, a, b⟩ => ((((l1 g).1 τ h).2.2.2.2 J).1 b) ▸ a,
    fun a => ⟨_, a, (((l1 g).1 τ h).2.2.2.2 _).2 rfl⟩⟩
theorem aevalIdentityExpNeZero {𝔥 : Lie g} {B v₀ L w₀} : existsMvPolynomialIdeal (n := n) 𝔥 B v₀ L w₀ ⊆ aevalIdentity_23 g n := by
  rintro p ⟨a, -, w, -, e⟩
  exact ⟨a.1, fun j => by rw [e]; exact exp_ne_zero _⟩

structure filterInProof_5 : Prop where
  H : LstSubgroupCondition
  l1 : coefficientNormImpl
  logLeMul : ModelSequenceOfBlowupsCondition
  dimInProof_5 : LieSubmoduleSubmoduleCondition_3
  mulVecLinArithmeticAction : SymplecticGroupSubDepCondition
  sizeInProof : LieIntegralBoundCondition
  modelInProof_3 : SubDerivationCondition
  lieInProof_5 : IsSymmSubDepCondition
  modelInProof_4 : LieSubmoduleSubmoduleCondition_7
  modelInProof_8 : IsOpenIsConnectedCondition_5
  b1Impl : B1Impl
namespace filterInProof_5
variable (Y : filterInProof_5)
include Y
theorem natDegreeEqEval (b : subringInProof_9 g r ℚ) {c : subalgebraInProof_3 r ℚ} (h : c.IsSymm) : mapMatrixIdentity_2 (mulMembership 1 b c) :=
  (((Y.H.prodEqMul g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, h, rfl⟩
theorem mulMembershipEqMorGt {τ : Pt g} (hτ : τ ∈ pNeEval g) (v : subringInProof_9 g r ℝ) {s : Pt r} (hs : s.IsSymm) (b : subringInProof_9 g r ℚ) {c : subalgebraInProof_3 r ℚ}
    (h : c.IsSymm) : castToBlocks (mulMembership 1 b c) (mvPolynomialEqAeval τ v s) = mvPolynomialEqAeval τ (v + matrixInProof_4 b) (s + matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) v)) ∧
      (s + matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) v)).IsSymm := by
  have e : toR (1 : matrixSymplecticGroup g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have a := ((Y.H.maxLeMaxRightMap g r).2.1 τ hτ v s hs).2.2.2.2 1 (one_mem _) b c h
  have b' := Y.H.isSymmInProof_5 1 b h v
  rw [mvPolynomialPolynomial_2] at b'
  rw [e, Matrix.one_mul] at a b'
  rw [((Y.H.l2Impl g).2.2.1 τ).1] at a
  exact ⟨a, hs.add (matrixIsSymm_3 b')⟩
theorem trans {α : matrixSymplecticGroup (g + r) ℚ} (p : mapMatrixIdentity_2 α) {𝔲 : Sub r} {𝔩 : Lie (g + r)} {T} (a : IntegralIdentityLogCondition 𝔩 T) (u : detNeAlgebraMap g 𝔲 ≤ 𝔩) :
    ∃ lieInProof_138, IntegralIdentityLogCondition lieInProof_138 (castToBlocks α T) ∧ detNeAlgebraMap g 𝔲 ≤ lieInProof_138 ∧ castToBlocks α '' submoduleSubmodule 𝔩 T = submoduleSubmodule lieInProof_138 (castToBlocks α T) ∧ minpolyIdentity lieInProof_138 (castToBlocks α T) = minpolyIdentity 𝔩 T := by
  obtain ⟨lieInProof_138, j⟩ := (Y.mulVecLinArithmeticAction _ _ p.1).1 𝔩
  obtain ⟨-, x, y, z⟩ := ((Y.modelInProof_3 g r _ p).2.2.2 𝔩 lieInProof_138 j).2.2 T a.1
  refine ⟨lieInProof_138, x a, fun A hA => ?_, y, z⟩
  have d := SymplecticGroup.symplectic_det p.1
  have e : α * (α⁻¹ * A * α) * α⁻¹ = A := by
    rw [Matrix.mul_assoc α⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ d, Matrix.mul_nonsing_inv_cancel_right _ _ d]
  have k := (j _).1 (u (((Y.modelInProof_3 g r _ p).2.1 𝔲 (α⁻¹ * A * α)).2 (by rw [e]; exact hA)))
  rwa [e] at k
theorem coneIdentityActIdentityEq {τ : Pt g} (hτ : τ ∈ pNeEval g) (v : idealMvPowerSeries_2 g → ℝ) (v₀ : idealMvPowerSeries_2 g → ℚ) (a₀ : ℚ) (w₀ : Fin n → ℚ) : ∃ t : ℂ, ∀ a w,
    castToBlocks (mulMembership 1 (comapIffValuation n v₀) (ringHomEqSupport a₀ w₀)) (mvPolynomialEqAeval τ (comapIffValuation n v) (ringHomEqSupport a w)) =
      mvPolynomialEqAeval τ (comapIffValuation n fun i => (v₀ i : ℝ) + v i) (ringHomEqSupport (a + t) fun j => (w₀ j : ℂ) + w j) := by
  obtain ⟨t, ht⟩ := existsMatrixMulAssoc (n := n) (fun i => (v₀ i : ℝ)) v
  have e1 : matrixInProof_4 (comapIffValuation n v₀) = comapIffValuation n fun i => (v₀ i : ℝ) := inrFIffSingleGt _ Rat.cast_zero v₀
  have e2 : matrixInProof_4 (ringHomEqSupport a₀ w₀) = ringHomEqSupport (a₀ : ℝ) fun j => (w₀ j : ℝ) := mapMatrixIdentity_11 (Rat.castHom ℝ) a₀ w₀
  have e3Impl : ∀ (a : ℝ) (w : Fin n → ℝ), matrixInProof_12 (ringHomEqSupport a w) = ringHomEqSupport (a : ℂ) fun j => (w j : ℂ) := mapMatrixIdentity_11 ofRealHom
  refine ⟨(((a₀ : ℝ) + 2⁻¹ * t : ℝ) : ℂ), fun a w => ?_⟩
  rw [(Y.mulMembershipEqMorGt hτ _ (isSymmInProof_13 a w) _ (isSymmInProof_13 a₀ w₀)).1, e1, e2, ht, starIdentity_5, totalDegreeLeA, e3Impl, totalDegreeLeA, ← addIdentity_178]
  congr 2
  · exact add_comm _ _
  · funext j
    simp [add_comm]
theorem move (𝔥 : Lie g) (B) (v₀ : idealMvPowerSeries_2 g → ℚ) (L) (a₀ : ℚ) (w₀ : Fin n → ℚ) :
    castToBlocks (mulMembership 1 (comapIffValuation n v₀) (ringHomEqSupport a₀ w₀)) '' submoduleLie_3 𝔥 B L = submoduleInProof_39 𝔥 B v₀ L w₀ := by
  ext T
  constructor
  · rintro ⟨_, ⟨τ, hτ, v, hvImpl, w, hw, a, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := Y.coneIdentityActIdentityEq hτ.1 v v₀ a₀ w₀
    exact ⟨τ, hτ, v, hvImpl, w, hw, _, ht a w⟩
  · rintro ⟨τ, hτ, v, hvImpl, w, hw, a, rfl⟩
    obtain ⟨t, ht⟩ := Y.coneIdentityActIdentityEq hτ.1 v v₀ a₀ w₀
    exact ⟨_, ⟨τ, hτ, v, hvImpl, w, hw, a - t, rfl⟩, by rw [ht, sub_add_cancel]⟩
theorem subringIsSymm_2 {𝔥 : Lie g} {B L} (t : ConstVarSaturationData (r := r) 𝔥 B L) {τ : Pt g} (hτ : τ ∈ pNeEval g) (v : subringInProof_9 g r ℝ) {s : Pt r}
    (hs : s.IsSymm) : IntegralIdentityLogCondition (OptimalSubvarieties.mk true 𝔥 B L) (mvPolynomialEqAeval τ v s) ↔ τ ∈ existsSurjectiveMapRingHom 𝔥 ∧ v ∈ submoduleMatrix_6 ℝ B ∧ s ∈ submoduleMatrix_6 ℂ L := by
  rw [((Y.lieInProof_5 g r _ (Y.H.zModIff hτ v hs)).2.1 𝔥 B L t).1, Y.H.subIsSymmEq hτ v hs, Y.H.morGtEqV hτ v hs, Y.H.sIdentity_12 hτ v hs,
    arithmeticMem Y.l1]
  exact and_congr_left' ⟨fun a => ⟨a.1, a.2.2⟩, fun a => ⟨a.1, t.1, a.2⟩⟩
theorem lieIffSubmoduleLie {𝔥 : Lie g} {B : Submodule ℚ (idealMvPowerSeries_2 g → ℚ)} {L : Submodule ℚ (Fin n → ℚ)}
    (t : ConstVarSaturationData 𝔥 (B.map (matrixInProof_582 ℚ (idealMvPowerSeries_2 g) n)) (subInProof_13 L)) (T) : IntegralIdentityLogCondition (lieInProof 𝔥 B L) T ↔ T ∈ submoduleLie_3 𝔥 B L := by
  constructor
  · intro a
    obtain ⟨τ, hτ, v, s, hs, rfl⟩ := Y.H.rep a.1
    obtain ⟨x, y, z⟩ := (Y.subringIsSymm_2 t hτ v hs).1 a
    obtain ⟨v', hvImpl, rfl⟩ := vIdentity_39.1 y
    obtain ⟨w, hw, a', rfl⟩ := iffSubmoduleMatrixSubmodule.1 z
    exact ⟨τ, x, v', hvImpl, w, hw, a', rfl⟩
  · rintro ⟨τ, hτ, v, hvImpl, w, hw, a, rfl⟩
    exact (Y.subringIsSymm_2 t hτ.1 _ (isSymmInProof_13 a w)).2 ⟨hτ, vIdentity_39.2 ⟨v, hvImpl, rfl⟩, iffSubmoduleMatrixSubmodule.2 ⟨w, hw, a, rfl⟩⟩
theorem mvPolynomialEqAeval_2 {𝔥 : Lie g} (h : MatrixMatrixCondition 𝔥) {B : Submodule ℚ (idealMvPowerSeries_2 g → ℚ)} (hB : ∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) (v₀)
    (L : Submodule ℚ (Fin n → ℚ)) (w₀) {τ} (hτ : τ ∈ existsSurjectiveMapRingHom 𝔥) : ∃ 𝔪 T, IntegralIdentityLogCondition 𝔪 T ∧ detNeAlgebraMap g (subInProof_14 n) ≤ 𝔪 ∧
    submoduleSubmodule 𝔪 T = submoduleInProof_39 𝔥 B v₀ L w₀ ∧ 2 * minpolyIdentity 𝔪 T = 2 * SiegelModularVarieties.minpolyIdentity 𝔥 τ + Module.finrank ℚ (B.map (matrixInProof_582 ℚ (idealMvPowerSeries_2 g) n)) +
      2 * Module.finrank ℚ (subInProof_13 L) := by
  have t := triImpl h hB L
  obtain ⟨k1Impl, k2Impl, k3, k4⟩ := (Y.H.m1 g (n + 1)).2.2.2 true _ _ _ t
  have a := (Y.lieIffSubmoduleLie t _).2 ⟨τ, hτ, 0, zero_mem _, 0, zero_mem _, 0, rfl⟩
  obtain ⟨𝔪, x, y, z, d⟩ := Y.trans (Y.natDegreeEqEval (comapIffValuation n v₀) (isSymmInProof_13 0 w₀)) (𝔲 := subInProof_14 n) a fun A hA => by
    obtain ⟨S, hS, rfl⟩ := ((Y.H.m1 g (n + 1)).2.2.1 _ A).1 hA
    exact (k1Impl _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, Submodule.mem_sup_left hS, rfl⟩
  refine ⟨𝔪, _, x, y, ?_, ?_⟩
  · rw [← z, ← Y.move 𝔥 B v₀ L 0 w₀]
    exact congrArg _ (Set.ext fun T => (submoduleSubmoduleIff_8 a T).trans (Y.lieIffSubmoduleLie t T))
  · have := (((Y.lieInProof_5 g (n + 1) _ a.1).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _ ((k1Impl _).2
      ⟨1, fun e => absurd e (by decide), 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩))).2.2.2
      (((Y.sizeInProof g (n + 1)).2.2 _ a.1).2.2.1 _ a).1).2.2
    rw [k2Impl, k3, k4, Y.H.subIsSymmEq hτ.1 _ (isSymmInProof_13 0 0)] at this
    rw [d]
    exact this
theorem spanBoundIdentity_7 (M : ℕ) {τ : Pt g} (hτ : τ ∈ pNeEval g) (x : idealMvPowerSeries_2 g → ℝ) (u : Fin n → ℂ) :
    co M (mvPolynomialPolynomial_3 (τ, mapsToIdentity τ x, fun j => eeImpl (u j))) = co M (mvPolynomialEqAeval τ (comapIffValuation n x) (ringHomEqSupport (inrFIff τ x) u)) := by
  obtain ⟨k, hk⟩ := addIdentity_470 u
  rw [inrFIffIdentity, hk, singleIdentity_73, add_right_comm, totalDegreeLeA 0 _ u, zero_add, add_zero]
  have s1 := isSymmInProof_13 (inrFIff τ x) u
  have s2 := s1.add (isSymmInProof_13 0 fun j => (k j : ℂ))
  funext o
  rw [(((Y.b1Impl g _).1 _ (Y.H.zModIff hτ _ s1)).2.2.2 M o).1, (((Y.b1Impl g _).1 _ (Y.H.zModIff hτ _ s2)).2.2.2 M o).1,
    Y.H.subIsSymmEq hτ _ s1, Y.H.subIsSymmEq hτ _ s2, Y.H.morGtEqV hτ _ s1, Y.H.morGtEqV hτ _ s2, Y.H.sIdentity_12 hτ _ s1, Y.H.sIdentity_12 hτ _ s2, mulEqPow]
variable {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))}
theorem aevalIff_7 (D : distLeAdd g (n + 1) M (subInProof_14 n)) {τ : Pt g} (hτ : τ ∈ pNeEval g) (x : idealMvPowerSeries_2 g → ℝ) (u : Fin n → ℂ) {T}
    (hT : T ∈ detEqUniv g (n + 1)) : IdealIndRenameBindData (D.θ (mvPolynomialPolynomial_3 (τ, mapsToIdentity τ x, fun j => eeImpl (u j)))) (D.θ T) ↔
      ∃ γ ∈ subgroupInProof_5 g (n + 1) M, ∃ a, T = arithmeticActionImpl γ.1 (mvPolynomialEqAeval τ (comapIffValuation n x) (ringHomEqSupport a u)) := by
  have s1 := isSymmInProof_13 (inrFIff τ x) u
  have m := Y.H.zModIff hτ (comapIffValuation n x) s1
  have k : ∀ t : ℂ, mvPolynomialEqAeval τ (comapIffValuation n x) (ringHomEqSupport (inrFIff τ x) u) + distBound_6 g (t • single 0 0 1) = mvPolynomialEqAeval τ (comapIffValuation n x) (ringHomEqSupport (inrFIff τ x + t) u) :=
    fun t => by rw [← Y.H.addIdentity_49 hτ _ s1, singleIdentity_73, totalDegreeLeA, add_zero]
  rw [distLeAdd.θ, distLeAdd.θ, Y.spanBoundIdentity_7 M hτ, D.sep _ m T hT, (((Y.sizeInProof g _).2.2 _ m).2.2.2.2.2 _ D.symm).2.2.2, submoduleMatrixEqSubmodule]
  refine exists_congr fun γ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, h, rfl⟩, e⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨_, by rw [e, k]⟩
  · rintro ⟨a, e⟩
    exact ⟨_, ⟨_, Submodule.mem_span_singleton.2 ⟨a - inrFIff τ x, rfl⟩, by rw [k, add_sub_cancel]⟩, e⟩
theorem liftIdentity_7 (submoduleInProof_8 : OffMonoBaseVarTData g (n + 1) M 𝒯) (D : distLeAdd g (n + 1) M (subInProof_14 n)) (𝔥 : Lie g) (B v₀ L w₀) :
    up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 (existsMvPolynomialIdeal 𝔥 B v₀ L w₀) = fixedFieldMemIcc (subgroupInProof_5 g (n + 1) M) (submoduleInProof_39 𝔥 B v₀ L w₀) := by
  ext T
  constructor
  · rintro ⟨hT, ⟨τ, z, y⟩, ⟨hτ, ⟨v, hvImpl, e⟩, w, hw, e'⟩, p⟩
    obtain rfl : z = mapsToIdentity τ fun i => (v₀ i : ℝ) + v i := e
    obtain rfl : y = fun j => eeImpl ((w₀ j : ℂ) + w j) := e'
    obtain ⟨γ, hγ, a, e⟩ := (Y.aevalIff_7 D (τ := τ) hτ.1 (fun i => (v₀ i : ℝ) + v i) (fun j => (w₀ j : ℂ) + w j) hT).1 p
    exact ⟨γ, hγ, _, ⟨τ, hτ, v, hvImpl, w, hw, a, rfl⟩, e⟩
  · rintro ⟨γ, hγ, _, ⟨τ, hτ, v, hvImpl, w, hw, a, rfl⟩, rfl⟩
    have hT := Y.H.aevalMemO ((submoduleInProof_8.mem γ).1 hγ).1 (Y.H.zModIff hτ.1 (comapIffValuation n fun i => (v₀ i : ℝ) + v i)
      (isSymmInProof_13 a fun j => (w₀ j : ℂ) + w j))
    exact ⟨hT, (τ, mapsToIdentity τ fun i => (v₀ i : ℝ) + v i, fun j => eeImpl ((w₀ j : ℂ) + w j)), ⟨hτ, ⟨v, hvImpl, rfl⟩, w, hw, rfl⟩,
      (Y.aevalIff_7 D hτ.1 (fun i => (v₀ i : ℝ) + v i) (fun j => (w₀ j : ℂ) + w j) hT).2 ⟨γ, hγ, a, rfl⟩⟩
theorem univEqRootIff {𝔰 : Lie g} (h : existsSurjectiveMapRingHom 𝔰 = pNeEval g) : aevalIdentity_23 g n = existsMvPolynomialIdeal 𝔰 ⊤ 0 ⊤ 0 := by
  refine le_antisymm ?_ aevalIdentityExpNeZero
  rintro ⟨τ, z, y⟩ ⟨hτ, hy⟩
  have t : rankLeMinpoly (mvPolynomialPolynomial_3 (n := 0) (τ, z, 0)) = τ := by ext i j; simp [rankLeMinpoly, mvPolynomialPolynomial_3]
  have m : mvPolynomialPolynomial_3 (n := 0) (τ, z, 0) ∈ detEqUniv g (0 + 1) :=
    ⟨(Matrix.IsSymm.fromBlocks hτ.1 rfl (isSymm_diagonal _)).submatrix _, by
      have : rankLeMinpoly (mvPolynomialPolynomial_3 (n := 0) (τ, z, 0)) ∈ pNeEval g := by rw [t]; exact hτ
      exact this⟩
  have e := ((Y.H.maxLeMaxRightMap g _).1 _ m).1
  rw [t] at e
  generalize morGt (mvPolynomialPolynomial_3 (n := 0) (τ, z, 0)) = v at e
  refine ⟨h.ge hτ, ⟨fun i => v i 0, submoduleEqTop_2 _, funext fun i => ?_⟩, fun j => log (y j) / (2 * Real.pi * I), submoduleEqTop_2 _,
    funext fun j => ?_⟩
  · have := congrFun (congrFun e (Fin.castAdd _ i)) (Fin.natAdd g 0)
    simp only [mvPolynomialEqAeval, mvPolynomialPolynomial_3, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₂] at this
    simp only [Pi.zero_apply, Rat.cast_zero, zero_add]
    exact this.symm
  · simp only [Pi.zero_apply, Rat.cast_zero, zero_add, eeImpl]
    rw [mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (hy j)]
theorem subgroupIdentity_2 (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) {γ : submoduleAddSubmonoid (g + r)} (hγ : γ ∈ subgroupInProof_5 g r M) {X : Set (Pt (g + r))} (hX : X ⊆ detEqUniv g r) :
    fixedFieldMemIcc (subgroupInProof_5 g r M) (arithmeticActionImpl γ.1 '' X) = fixedFieldMemIcc (subgroupInProof_5 g r M) X := by
  have p := fun δ (h : δ ∈ subgroupInProof_5 g r M) => ((submoduleInProof_8.mem δ).1 h).1
  ext T
  constructor
  · rintro ⟨δ, hδ, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem hδ hγ, x, hx, (Y.H.addMemIsUnitNonsingInvIff (p _ hγ) (p _ hδ) (hX hx)).symm⟩
  · rintro ⟨δ, hδ, x, hx, rfl⟩
    have k := mul_mem hδ (inv_mem hγ)
    refine ⟨_, k, _, ⟨x, hx, rfl⟩, ?_⟩
    rw [← Y.H.addMemIsUnitNonsingInvIff (p _ hγ) (p _ k) (hX hx), inv_mul_cancel_right]
theorem arithmeticActionEqSubmodule {γ : submoduleAddSubmonoid (g + r)} (p : baseVarInProof γ) {𝔲 : Sub r} {𝔩 : Lie (g + r)} {T} (a : IntegralIdentityLogCondition 𝔩 T) (u : detNeAlgebraMap g 𝔲 ≤ 𝔩) :
    ∃ lieInProof_138 T', IntegralIdentityLogCondition lieInProof_138 T' ∧ detNeAlgebraMap g 𝔲 ≤ lieInProof_138 ∧ arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 T = submoduleSubmodule lieInProof_138 T' := by
  obtain ⟨lieInProof_138, x, y, z, -⟩ := Y.trans ((Y.H.prodEqMul g r).2.2.1 γ p).1 a u
  rw [show arithmeticActionImpl γ.1 = castToBlocks (derivationInProof γ.1) from funext (arithmeticActionIdentity_9 _)]
  exact ⟨lieInProof_138, _, x, y, z⟩
theorem finrankBound_4 (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) {𝔲 : Sub r} {𝔩 𝔪 : Lie (g + r)} {T T₀} (a : IntegralIdentityLogCondition 𝔩 T) (u : detNeAlgebraMap g 𝔲 ≤ 𝔩) (a₀ : IntegralIdentityLogCondition 𝔪 T₀)
    (u₀ : detNeAlgebraMap g 𝔲 ≤ 𝔪) (h : fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔩 T) ⊆ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔪 T₀)) :
    ∃ lieInProof_138 T', IntegralIdentityLogCondition lieInProof_138 T' ∧ detNeAlgebraMap g 𝔲 ≤ lieInProof_138 ∧ submoduleSubmodule lieInProof_138 T' ⊆ submoduleSubmodule 𝔪 T₀ ∧ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔩 T) = fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule lieInProof_138 T') := by
  have one : ∀ T : Pt (g + r), arithmeticActionImpl (1 : submoduleAddSubmonoid (g + r)).1 T = T := fun T => by
    rw [arithmeticActionIdentity_9, show derivationInProof (1 : submoduleAddSubmonoid (g + r)).1 = 1 from colIdentityMemValuationSubring.oneIdentity_5]; exact ((Y.H.l2Impl _).2.2.1 T).1
  have inlEqMvPolynomial : ∀ {𝔨 : Lie (g + r)} {T}, IntegralIdentityLogCondition 𝔨 T → SubSubmoduleCondition 𝔨 T := fun a => (((Y.sizeInProof g r).2.2 _ a.1).2.2.1 _ a).1
  have : Countable (matrixSymplecticGroup (g + r) ℤ) := inferInstanceAs (Countable (idealMvPowerSeries_2 (g + r) → idealMvPowerSeries_2 (g + r) → ℤ))
  obtain ⟨D, Φ, Ξ, c⟩ := Y.modelInProof_4 g r 𝔩 T (inlEqMvPolynomial a)
  obtain ⟨oneMemPow, powBoundInProof, oneBound, -, powBoundInProof_18⟩ := c.op
  obtain ⟨_, ⟨γ, hγ, rfl⟩, k⟩ := Y.modelInProof_8 g r _ D Φ ((fun γ : submoduleAddSubmonoid (g + r) => arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔪 T₀) '' (subgroupInProof_5 g r M : Set _)) oneMemPow
    (powBoundInProof.isConnected ⟨0, oneBound⟩) c.analyticAtGtPolynomial ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨𝔨, T', x, -, z⟩ := Y.arithmeticActionEqSubmodule ((submoduleInProof_8.mem γ).1 hγ).1 a₀ u₀
      exact ⟨𝔨, T', inlEqMvPolynomial x, z⟩) (fun T hT => (powBoundInProof_18.le hT).1)
    ⟨0, oneBound, Filter.mem_of_superset (oneMemPow.mem_nhds oneBound) fun w hw => by
      obtain ⟨γ, hγ, x, hx, e⟩ := h ⟨1, one_mem _, Φ w, powBoundInProof_18.le ⟨w, hw, rfl⟩, (one _).symm⟩
      exact ⟨_, ⟨γ, hγ, rfl⟩, x, hx, e.symm⟩⟩
  have p := ((submoduleInProof_8.mem γ).1 hγ).1
  obtain ⟨lieInProof_138, T', x, y, z⟩ := Y.arithmeticActionEqSubmodule (baseVarInProof.fderivIdentity p) a u
  refine ⟨lieInProof_138, T', x, y, ?_, by rw [← z, Y.subgroupIdentity_2 submoduleInProof_8 (inv_mem hγ) fun T hT => hT.1]⟩
  rw [← z]
  rintro _ ⟨T₁, h₁, rfl⟩
  obtain ⟨T₂, h₂, rfl⟩ := k (powBoundInProof_18.ge h₁)
  rw [← Y.H.addMemIsUnitNonsingInvIff p (baseVarInProof.fderivIdentity p) h₂.1, inv_mul_cancel, one]
  exact h₂
theorem submoduleIdentity {𝔩 : Lie (g + (n + 1))} {T} (a : IntegralIdentityLogCondition 𝔩 T) (u : detNeAlgebraMap g (subInProof_14 n) ≤ 𝔩) {𝔰 : Lie g} {B₀ x₀ L₀ y₀}
    (h : submoduleSubmodule 𝔩 T ⊆ submoduleInProof_39 𝔰 B₀ x₀ L₀ y₀) : ∃ (𝔥 : Lie g) (B : Submodule ℚ (idealMvPowerSeries_2 g → ℚ)) (v₀ : idealMvPowerSeries_2 g → ℚ)
      (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ), (existsSurjectiveMapRingHom 𝔥).Nonempty ∧ (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧
        submoduleSubmodule 𝔩 T = submoduleInProof_39 𝔥 B v₀ L w₀ := by
  obtain ⟨v₀, s₀, subIsSymm, hw⟩ := (Y.lieInProof_5 g _ T a.1).1
  obtain ⟨𝔨, x, y, z, -⟩ := Y.trans (Y.natDegreeEqEval v₀ subIsSymm) a u
  have back : castToBlocks (mulMembership 1 (-v₀) (-s₀)) '' submoduleSubmodule 𝔨 (castToBlocks (mulMembership 1 v₀ s₀) T) = submoduleSubmodule 𝔩 T := by
    have e : mulMembership (1 : matrixSymplecticGroup g ℚ) (-v₀) (-s₀) * mulMembership 1 v₀ s₀ = 1 := by
      rw [(((Y.H.prodEqMul g _).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((Y.H.prodEqMul g _).1 ℚ).2.1]
      congr 1 <;> simp [bkImpl]
    rw [← z, Set.image_image]
    refine (Set.image_congr fun T' hT' => ?_).trans (Set.image_id _)
    rw [← ((Y.H.modelInProof g _ T' hT'.1).2.2.2 _ (Y.natDegreeEqEval v₀ subIsSymm)).2.2 _ (Y.natDegreeEqEval (-v₀) subIsSymm.neg), e]
    exact ((Y.H.l2Impl _).2.2.1 T').1
  have isSymmInProof_35 := subIsSymm.neg
  generalize castToBlocks (mulMembership 1 v₀ s₀) T = T' at hw x back
  generalize -v₀ = b at back
  generalize -s₀ = c at back isSymmInProof_35
  have w := ((Y.sizeInProof g _).2.2 _ x.1).2.1 𝔨 x.2.2 hw
  obtain ⟨t, -, e, -⟩ := (Y.lieInProof_5 g _ T' x.1).2.2.1 𝔨 x.2.1 (LieSubalgebra.le_normalizer _ w)
  replace e := e w
  have hE : (single 0 0 1 : subalgebraInProof_3 (n + 1) ℚ) ∈ subInProof_7 𝔨 := Submodule.subset_span
    (y (((Y.H.m1 g _).2.2.1 _ _).2 ⟨_, Submodule.subset_span rfl, rfl⟩))
  generalize valuationBound_7 𝔨 = 𝔥 at t e
  generalize valuationEqOne_3 𝔨 = B at t e
  generalize subInProof_7 𝔨 = L at t e hE
  subst e
  obtain ⟨τ, hτ, v₁, s₁, hs₁, rfl⟩ := Y.H.rep x.1
  have d := ((Y.subringIsSymm_2 t hτ v₁ hs₁).1 x).1
  have key : ∀ v ∈ B, ∀ s ∈ L, (∀ i (j : Fin n), (v + b) i j.succ = 0) ∧
      (v = 0 → ∀ i j, i ≠ j → (s + c) i j = 0) := fun v hvImpl s hs => by
    have s1 : (s.map (Rat.cast : ℚ → ℂ)).IsSymm := (t.2.1 s hs).map _
    obtain ⟨q1Impl, q2Impl⟩ := Y.mulMembershipEqMorGt hτ (matrixInProof_4 v) s1 b isSymmInProof_35
    obtain ⟨τ', hτ', v', -, w', -, a', q3Impl⟩ := h (back.le ⟨_, (submoduleSubmoduleIff_8 x _).2 ((Y.subringIsSymm_2 t hτ (matrixInProof_4 v) s1).2
      ⟨d, Submodule.subset_span ⟨v, hvImpl, rfl⟩, Submodule.subset_span ⟨s, hs, rfl⟩⟩), q1Impl⟩)
    have q4Impl := (Y.H.morGtEqV hτ _ q2Impl).symm.trans ((congrArg morGt q3Impl).trans (Y.H.morGtEqV hτ'.1 _ (isSymmInProof_13 _ _)))
    have q5 := (Y.H.sIdentity_12 hτ _ q2Impl).symm.trans ((congrArg ssImpl q3Impl).trans (Y.H.sIdentity_12 hτ'.1 _ (isSymmInProof_13 _ _)))
    refine ⟨fun i j => ?_, fun e i j ne => ?_⟩
    · have : ((v i j.succ : ℚ) : ℝ) + (b i j.succ : ℚ) = 0 := congrFun (congrFun q4Impl i) j.succ
      rw [Matrix.add_apply]
      exact_mod_cast this
    · rw [e, show matrixInProof_4 (0 : subringInProof_9 g (n + 1) ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero,
        show bkImpl (matrixInProof_4 b) 0 = 0 by simp [bkImpl], smul_zero, add_zero] at q5
      have : ((s i j : ℚ) : ℂ) + (((c i j : ℚ) : ℝ) : ℂ) = 0 := (congrFun (congrFun q5 i) j).trans (valueEqZero_755 _ _ ne)
      rw [Matrix.add_apply]
      exact_mod_cast this
  obtain ⟨k1Impl, k2Impl⟩ := key 0 (zero_mem _) 0 (zero_mem _)
  replace k2Impl := k2Impl rfl
  rw [zero_add] at k1Impl k2Impl
  have eB : (B.comap (matrixInProof_582 ℚ (idealMvPowerSeries_2 g) n)).map (matrixInProof_582 ℚ (idealMvPowerSeries_2 g) n) = B := Submodule.map_comap_eq_self fun v hvImpl =>
    ⟨_, (vIdentity_37 fun i j => by simpa [k1Impl] using (key v hvImpl 0 (zero_mem _)).1 i j).symm⟩
  have eL : subInProof_13 (L.comap (finrankStrictBound ℚ n)) = L := by
    refine le_antisymm (sup_le (Submodule.span_le.2 (Set.singleton_subset_iff.2 hE)) (Submodule.map_comap_le _ _))
      fun s hs => ?_
    have e := sEqSucc (s := s) fun i j ne => by simpa [k2Impl i j ne] using (key 0 (zero_mem _) s hs).2 rfl i j ne
    refine iffSubmoduleIffSubmodule.2 ⟨_, ?_, _, e⟩
    have hs' : (ringHomEqSupport (s 0 0) fun j => s j.succ j.succ / 2) ∈ L := by rw [← e]; exact hs
    have := L.add_mem hs' (L.smul_mem (-s 0 0) hE)
    rw [singleIdentity_73, totalDegreeLeA, add_neg_cancel, add_zero] at this
    exact this
  refine ⟨𝔥, B.comap (matrixInProof_582 ℚ (idealMvPowerSeries_2 g) n), fun i => b i 0, L.comap (finrankStrictBound ℚ n), fun j => c j.succ j.succ / 2, ⟨τ, d⟩,
    fun a ha v hvImpl => ?_, ?_⟩
  · have := t.2.2.1 a ha (comapIffValuation n v) hvImpl
    rw [mulIdentity_174] at this
    exact this
  · rw [← back, ← Y.move _ _ _ _ (c 0 0), ← vIdentity_37 k1Impl, ← sEqSucc k2Impl]
    refine congrArg _ (Set.ext fun T => (submoduleSubmoduleIff_8 x T).trans ?_)
    rw [← Y.lieIffSubmoduleLie (by rw [eB, eL]; exact t), lieInProof, eB, eL]
end filterInProof_5
end U

open U in
theorem filterPairIdentity (pairIdentity : CoefficientNormConjData) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) (modelInProof_4 : LieSubmoduleSubmoduleCondition_7)
    (modelInProof_8 : IsOpenIsConnectedCondition_5) (b1Impl : B1Impl) (hb : MBImpl) : ValuationConditionAevalIdentity := by
  intro g n M c 𝒯 G D
  have Y : filterInProof_5 := ⟨⟨pairIdentity.coeffX, pairIdentity.submoduleMatrix_17, m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩, pairIdentity.coefficientNormInProof_4, pairIdentity.conjInProof_18, pairIdentity.coeffX_8, pairIdentity.coeffX_6, sizeInProof, modelInProof_3, lieInProof_5, modelInProof_4, modelInProof_8, b1Impl⟩
  have submoduleInProof_8 := hb g (n + 1) M c 𝒯 G
  obtain ⟨τ₀, h₀⟩ := (Y.l1 g).2.2.2
  obtain ⟨-, -, 𝔰, s1, s2, s3Impl⟩ := (Y.dimInProof_5 g τ₀).2.2.2 h₀
  obtain ⟨𝔪, T₀, a₀, u₀, e₀, d₀⟩ := Y.mvPolynomialEqAeval_2 (n := n) s1.2.1 (B := ⊤) (fun _ _ _ _ => trivial) 0 ⊤ 0 (s2.ge h₀)
  have top : up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 (aevalIdentity_23 g n) = fixedFieldMemIcc (subgroupInProof_5 g (n + 1) M) (submoduleSubmodule 𝔪 T₀) := by
    rw [Y.univEqRootIff s2, Y.liftIdentity_7 submoduleInProof_8, e₀]
  refine ⟨fun S' => ⟨?_, ?_⟩, 𝔪, T₀, a₀, u₀, top, ?_⟩
  · rintro ⟨h, 𝔩, T, a, u, rfl⟩
    obtain ⟨lieInProof_138, T', x, y, z, e⟩ := Y.finrankBound_4 submoduleInProof_8 a u a₀ u₀ (h.trans top.le)
    obtain ⟨𝔥, B, v₀, L, w₀, p, q, e'⟩ := Y.submoduleIdentity x y (z.trans e₀.le)
    exact ⟨𝔥, B, v₀, L, w₀, p, q, by rw [e, e', Y.liftIdentity_7 submoduleInProof_8]⟩
  · rintro ⟨𝔥, B, v₀, L, w₀, ⟨τ, hτ⟩, q, rfl⟩
    refine ⟨fun T ⟨a, p, b, e⟩ => ⟨a, p, aevalIdentityExpNeZero b, e⟩, ?_⟩
    obtain ⟨topInProof_69, t1, t2⟩ := (Y.logLeMul g).2.1
    have e1 : submoduleInProof_2 (𝔥 ⊓ topInProof_69) = submoduleInProof_2 𝔥 ⊓ submoduleInProof_2 topInProof_69 := by rw [← sInf_pair, (Y.logLeMul g).1, iInf_pair]
    have e2 : existsSurjectiveMapRingHom (𝔥 ⊓ topInProof_69) = existsSurjectiveMapRingHom 𝔥 := Set.ext fun τ => by
      rw [arithmeticMem Y.l1, arithmeticMem Y.l1, e1]
      exact and_congr_right fun h => and_iff_left ((t2 _).2 ((Y.l1 g).1 τ h).2.1)
    obtain ⟨submoduleInProof_681, T', a, u, e, -⟩ := Y.mvPolynomialEqAeval_2 (𝔥 := 𝔥 ⊓ topInProof_69) (fun A hA => (t1 A).1 hA.2) (fun a ha => q a ha.1) v₀ L w₀ (e2.ge hτ)
    exact ⟨submoduleInProof_681, T', a, u, by rw [Y.liftIdentity_7 submoduleInProof_8, e, submoduleInProof_39, submoduleInProof_39, e2]⟩
  · rw [s3Impl, matrixEqAdd_16, addIdentity_512] at d₀
    omega

end OptimalSubvarieties.JacobiForms

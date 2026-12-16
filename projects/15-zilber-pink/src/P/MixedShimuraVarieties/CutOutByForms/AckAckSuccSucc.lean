import P.MixedShimuraVarieties.CutOutByForms.MatrixSubmoduleCompletionCondition
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.PureShimuraBounds.CongruenceSpans.CheckSynthOrderLtAckRight

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.LeOfAddRightLeOfNatLeTheory
attribute [local irreducible] SiegelOptimalBounds.E SiegelOptimalBounds.iteratedTower
open PureShimuraBounds (submoduleCompletion IsAlgebraicSubringCondition mvPowerSeries_3 ContainsSpecialLinearImpl A)
open SiegelOptimalBounds (E)
section
variable {F : ℕ → ℕ} {x i j a b : ℕ}
def L (F : ℕ → ℕ) (x i a : ℕ) : Prop := a ≤ F^[i] x
theorem ackBound_6 (m n k : ℕ) : ack m (n + k) ≤ ack (m + k) n := by
  induction k generalizing m with
  | zero => exact le_rfl
  | succ k ih => exact (ack_succ_right_le_ack_succ_left m (n + k)).trans ((ih (m + 1)).trans_eq (by rw [Nat.add_right_comm]; rfl))
variable (g : submoduleCompletion F)
include g
theorem L.finsuppAntidiagIffDegree (h : L F x i a) (l : i ≤ j := by norm_num) : L F x j a := le_trans h (powBoundInProof_28 g l x)
theorem L.up (h : L F x i a) : L F x (i + 1) (F a) := powBoundInProof_66 g h
theorem L.hasDerivAtGtAeval (h : L F x i a) : L F x (i + 1) (A 1 a) := ((monotoneIterateOfIdLeLtAckRightLe_2 (by norm_num) a).trans (g.le a)).trans (h.up g)
theorem L.mulEqDiagonal (h : L F x i a) (h' : L F x j b) {c : ℕ} (l : ∀ y, a ≤ y → b ≤ y → c ≤ (y + 3) ^ (y + 3)) : L F x (max i j + 1) c :=
  (l _ (h.finsuppAntidiagIffDegree g (le_max_left i j)) (h'.finsuppAntidiagIffDegree g (le_max_right i j))).trans
    (((PureShimuraBounds.N.polynomialIdentity_2 _).trans (PureShimuraBounds.N.factorialBound _)).trans (L.hasDerivAtGtAeval g (le_refl (F^[max i j] x))))
theorem L.evalIdentity_4 (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a ^ b) := h.mulEqDiagonal g h' fun y u v =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
theorem L.evalGtIdentity (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a * b) := h.mulEqDiagonal g h' fun y u v =>
  le_trans (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_right (n := y + 3) (i := 2) (by omega) (by omega))
theorem L.ad (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a + b) := h.mulEqDiagonal g h' fun y u v =>
  le_trans (by nlinarith) (Nat.pow_le_pow_right (n := y + 3) (i := 2) (by omega) (by omega))
theorem L.maxFactorial (h : L F x i a) : L F x (max i i + 1) a.factorial := le_trans (Nat.factorial_le_pow a) (h.evalIdentity_4 g h)
theorem fin (hF : ∀ R, ContainsSpecialLinearImpl R → F R ≤ ack 23 R) (powBoundCastInjective : ContainsSpecialLinearImpl x) (i : ℕ) : F^[i] x ≤ ack 24 (x + i) := by
  induction i with
  | zero => exact (lt_ack_right 24 x).le
  | succ i ih =>
    have e : ack 24 (x + (i + 1)) = ack 23 (ack 24 (x + i)) := ack_succ_succ 23 _
    rw [Function.iterate_succ_apply', e]
    exact (g.mono ih).trans (hF _ (le_trans powBoundCastInjective ((Nat.le_add_right x i).trans (lt_ack_right 24 _).le)))
theorem ackBound (hF : ∀ R, ContainsSpecialLinearImpl R → F R ≤ ack 23 R) {s g₀ r R M R₂ δ : ℕ} (hR : R = F (s + 65536)) (l : g₀ + r ≤ R)
    (hM : M = (E 9 (g₀ + 65536) + F R).factorial) (bM : ContainsSpecialLinearImpl M) (h₂ : R₂ = E 95 M + R) (hb : b ≤ (r * r + 1) * M ^ (g₀ + g₀) * F R₂) :
    A 1 (F (A 1 (F (F (A 1 (δ + F (R + M)) + R₂) + R₂) + (b + 65536)) + R₂) + F (R + M)) ≤ ack 26 (δ + s + 1) := by
  have t : δ + s + 65536 + 19 ≤ ack 26 (δ + s) := by
    refine le_trans ?_ (ackBound_6 3 (δ + s) 23)
    have := Nat.lt_two_pow_self (n := δ + s)
    rw [ack_three, add_assoc (δ + s) 23 3, pow_add]
    omega
  have e : ack 26 (δ + s + 1) = ack 25 (ack 26 (δ + s)) := ack_succ_succ 25 _
  rw [e]
  refine le_trans ?_ ((fin g hF (Nat.le_add_left _ (δ + s)) 19).trans (ack_le_ack (by norm_num) t))
  obtain ⟨x, hx⟩ : ∃ x, δ + s + 65536 = x := ⟨_, rfl⟩
  rw [hx]
  have d : L F x 0 δ := show δ ≤ x by omega
  have n : L F x 0 65536 := show 65536 ≤ x by omega
  have n1 : L F x 0 1 := show 1 ≤ x by omega
  have constantSizeCInProof : L F x 1 R := hR ▸ L.up g (i := 0) (show s + 65536 ≤ x by omega)
  have elimMono : L F x 1 g₀ := (Nat.le_of_add_right_le l).trans constantSizeCInProof
  have ar : L F x 1 r := (Nat.le_of_add_left_le l).trans constantSizeCInProof
  have a3 : L F x 3 (E 9 (g₀ + 65536)) := ackBoundPowBound g (Nat.le_add_left _ _) ((elimMono.ad g n).finsuppAntidiagIffDegree g (j := 2))
  have elimInProof_8 : L F x 5 M := hM ▸ ((a3.ad g (constantSizeCInProof.up g)).maxFactorial g).finsuppAntidiagIffDegree g
  have ackBound_3 : L F x 6 (E 95 M) := ackBoundPowBound g bM elimInProof_8
  have a2 : L F x 7 R₂ := h₂ ▸ (ackBound_3.ad g constantSizeCInProof).finsuppAntidiagIffDegree g
  have differentiableOnIdentity : L F x 9 b := le_trans hb ((((((ar.evalGtIdentity g ar).ad g n1).evalGtIdentity g (elimInProof_8.evalIdentity_4 g (elimMono.ad g elimMono))).evalGtIdentity g (a2.up g))).finsuppAntidiagIffDegree g (j := 9))
  have a7 : L F x 7 (F (R + M)) := ((constantSizeCInProof.ad g elimInProof_8).up g).finsuppAntidiagIffDegree g
  have b1Impl : L F x 13 _ := (((((((d.ad g a7).hasDerivAtGtAeval g).ad g a2).up g).ad g a2).up g)).finsuppAntidiagIffDegree g
  exact (((((((b1Impl.ad g (differentiableOnIdentity.ad g n)).hasDerivAtGtAeval g).ad g a2).up g).ad g a7).hasDerivAtGtAeval g)).finsuppAntidiagIffDegree g (j := 19)
end
open Matrix PureShimura MixedShimura
variable {n R R' : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {Γ : Subgroup (memPts n)}
theorem ht {x : Fin n → ℚ} (h : matrixInProof_38 R x) (l : R ≤ R') : matrixInProof_38 R' x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem aevalEqRange {V} (h : CutOutInWeight D μ₀ Γ R V) (l : R ≤ R') : CutOutInWeight D μ₀ Γ R' V := h.imp fun _ t => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := t.1 m; ⟨k, a.trans l, s, f, fun χ o => ⟨ht (b χ o).1 l, (b χ o).2⟩, c⟩, t.2⟩
theorem logHeightBound {C C' : ℕ → ℕ} (h : OptimalBound D μ₀ Γ C) (l : ∀ δ, C δ ≤ C' δ) : OptimalBound D μ₀ Γ C' := fun V v => ⟨(h V v).1, fun δ c =>
  let ⟨a, b, d⟩ := (h V v).2 δ c; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z => ⟨aevalEqRange z.1 (l δ), z.2⟩⟩⟩
theorem cardDistinct (h : MatrixDerivationCondition D R) (l : R ≤ R') : MatrixDerivationCondition D R' := ⟨h.1.trans l, fun i j k => (h.2.1 i j k).trans (Nat.cast_le.2 l), ht h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ m => ⟨m.1, ht m.2 l⟩)⟩
theorem comapDistinct (h : Index D μ₀ Γ R) (l : R ≤ R') : Index D μ₀ Γ R' := ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem coeffGt {K : Type} [CommRing K] {z : K} (h : IsAlgebraicSubringCondition R z) (l : R ≤ R') : IsAlgebraicSubringCondition R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
theorem sd {D : Dt} (h : mvPowerSeries_3 D R) (l : R ≤ R') : mvPowerSeries_3 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun j => coeffGt (h.2.2 j) l⟩
theorem mulBoundInProof {g : ℕ} {B : SubmoduleFinAttributeCandData g} (h : genSubgroupEquiv B R) (l : R ≤ R') : genSubgroupEquiv B R' := ⟨sd h.1 l, sd h.2.1 l, sd h.2.2.1 l, fun x y z => coeffGt (h.2.2.2 x y z) l⟩
theorem starIdentity_2 {g r : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} {e : RankMatrixCondition D μ₀ r B 𝔲} (h : AevalIffMatrixCondition e R) (l : R ≤ R') : AevalIffMatrixCondition e R' :=
  let ⟨a, b, c, d, f, i⟩ := h
  ⟨cardDistinct a l, b.trans l, mulBoundInProof c l, fun x y => coeffGt (d x y) l, fun x y z => coeffGt (f x y z) l,
    i.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ k => ⟨fun x y => (k.1 x y).trans (Nat.cast_le.2 l), k.2⟩⟩)⟩
theorem cardLePow_10 (g r M : ℕ) : Fintype.card (OptimalSubvarieties.elimAddCases g r M) ≤ (r * r + 1) * M ^ (g + g) := by
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)

theorem adjoinEqTop_6 : ExplicitConstantsFormCondition := fun lm rangeIdentityPderivIdentity pderivIdentity_3 sat ixImpl F S g1 hF nm emb grp sumMemMap all n D μ₀ Γ s h₀ h₁ h₂ => by
  have grImpl : submoduleCompletion F := g1.tosubmoduleCompletion
  have lt := rStrictBound grImpl
  obtain ⟨g, r, B, 𝔲, e, s1⟩ := emb n D μ₀ h₀ (s + 65536) (Nat.le_add_left _ _) (cardDistinct h₁ (Nat.le_add_right _ _))
  have tendstoGtAtTop := (lt (s + 65536)).le
  generalize hR : F (s + 65536) = R at s1 tendstoGtAtTop
  obtain ⟨M, hM⟩ : ∃ M, M = (E 9 (g + 65536) + F R).factorial := ⟨_, rfl⟩
  have lv : ∀ k ≤ 9, MixedSiegelBounds.subringInProof k g M := fun k l => ⟨(Nat.factorial_pos _).trans_eq hM.symm,
    (Nat.factorial_dvd_factorial ((SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe l _).trans (Nat.le_add_right _ _))).trans hM.symm.dvd⟩
  have lR := (lt R).le
  have m0 := (lv 9 le_rfl).1
  have maxLeMaxRightMap : 3 ∣ M := (Nat.dvd_factorial (by norm_num) (by omega)).trans hM.symm.dvd
  have bM : ContainsSpecialLinearImpl M := le_trans (show 65536 ≤ E 9 (g + 65536) + F R by omega) ((Nat.self_le_factorial _).trans_eq hM.symm)
  obtain ⟨Λ, gp, i1Impl⟩ := grp n D μ₀ h₀ g r B 𝔲 e R s1 M m0
    ((Nat.factorial_dvd_factorial (Nat.le_add_left _ _)).trans hM.symm.dvd)
  obtain ⟨R₂, h2⟩ : ∃ R₂, R₂ = E 95 M + R := ⟨_, rfl⟩
  have l2Impl : R ≤ R₂ := by omega
  have prodEqMul : M ≤ R₂ := (SiegelOptimalBounds.rBound 95 M).trans (by omega)
  have s2 := starIdentity_2 s1 l2Impl
  have L := lm g M (lv 7 (by norm_num)) r B _ _ _ ((S.C B.D).base M m0 maxLeMaxRightMap).1
  obtain ⟨topIdentity_2, mp, du⟩ := pderivIdentity_3 n D μ₀ h₀ g r B 𝔲 e M _ _ Λ L gp
  obtain ⟨totalDegreeIffEval, up⟩ := du _ (sumMemMap n D μ₀ h₀ g r B 𝔲 e R₂ M Λ s2 (lv 9 le_rfl) prodEqMul gp)
  obtain ⟨𝒯, minpolyIdentity⟩ := L.mod
  have finsuppAntidiagIffDegree : Monotone fun δ => F (δ + R₂) := fun _ _ l => grImpl.mono (by omega)
  have r1 : R ≤ F (R + M) := (Nat.le_add_right _ _).trans (lt _).le
  have k := rangeIdentityPderivIdentity n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ _ gp.1 minpolyIdentity topIdentity_2 mp (Nat.le_add_left _ _)
    (Nat.le_add_right _ _) finsuppAntidiagIffDegree (fun x => (Nat.le_add_right _ _).trans (lt _).le) totalDegreeIffEval up
    (all g r M R₂ B (lv 9 le_rfl) ⟨by omega, s2.2.1⟩ s2.2.2.1)
  refine logHeightBound (ixImpl n D μ₀ h₀ Λ Γ _ _ ((Nat.le_add_left _ _).trans (tendstoGtAtTop.trans r1)) (cardDistinct s1.1 r1) i1Impl (comapDistinct h₂ (by omega))
    (fun _ _ l => finsuppAntidiagIffDegree (ack_mono_right 6 (Nat.add_le_add_right (finsuppAntidiagIffDegree (finsuppAntidiagIffDegree l)) _)))
    (sat n D μ₀ h₀ Λ _ gp.1 k)) fun δ => ackBound grImpl hF hR.symm s1.2.1 hM bM h2 ?_
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (cardLePow_10 _ _ _) (nm.nm _ M R₂ s2.2.2.1.1 ⟨m0, maxLeMaxRightMap, prodEqMul⟩).r
end MixedShimuraBounds.LeOfAddRightLeOfNatLeTheory

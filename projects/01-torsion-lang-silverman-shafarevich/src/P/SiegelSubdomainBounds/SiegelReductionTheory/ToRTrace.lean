import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint
import P.SiegelSubdomainBounds.SiegelReductionTheory.AnalyticAtValuationSubring
import P.SiegelSubdomainBounds.SiegelReductionTheory.SubmoduleIdentityLie
import P.SiegelSubdomainBounds.SiegelReductionTheory.Submodule
import P.MumfordTateHeights.ThetaFunctions.MvPolynomial
import P.MumfordTateHeights.ThetaFunctions.CardMatrix

set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace TorsionPoints.P.MemToSubmoduleLieDefTheory

variable {g : ℕ}

theorem toRIdentity_2 (a b : SiegelModularVarieties.matrixSymplecticGroup g ℚ) : SiegelModularVarieties.toR (a * b) = SiegelModularVarieties.toR a * SiegelModularVarieties.toR b := by
  ext i j; simp [SiegelModularVarieties.toR, Matrix.mul_apply]

theorem toREqTrace_2 (a : SiegelModularVarieties.matrixSymplecticGroup g ℚ) : (SiegelModularVarieties.toR a).trace = (a.trace : ℝ) := by
  simp [SiegelModularVarieties.toR, Matrix.trace]

theorem toRIdentity_4 (a b : SiegelModularVarieties.matrixSymplecticGroup g ℚ) : SiegelModularVarieties.toR (a + b) = SiegelModularVarieties.toR a + SiegelModularVarieties.toR b := by
  ext i j; simp [SiegelModularVarieties.toR]

theorem toRIdentity_3 (r : ℚ) (a : SiegelModularVarieties.matrixSymplecticGroup g ℚ) : SiegelModularVarieties.toR (r • a) = (r : ℝ) • SiegelModularVarieties.toR a := by
  ext i j; simp [SiegelModularVarieties.toR]

theorem toREqZero_2 : SiegelModularVarieties.toR (0 : SiegelModularVarieties.matrixSymplecticGroup g ℚ) = 0 := by
  ext i j; simp [SiegelModularVarieties.toR]

theorem supportIdentity (S : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ)) (w : SiegelModularVarieties.matrixSymplecticGroup g ℚ) (h : ∀ a ∈ S, (w * a).trace = 0) :
    ∀ Z ∈ SiegelModularVarieties.submoduleInProof_81 S, (SiegelModularVarieties.toR w * Z).trace = 0 := by
  intro Z hZImpl
  induction hZImpl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    change (SiegelModularVarieties.toR w * SiegelModularVarieties.toR a).trace = 0
    rw [← toRIdentity_2, toREqTrace_2, h a ha, Rat.cast_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

theorem specIdentity_2 (S : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ)) (z : SiegelModularVarieties.matrixSymplecticGroup g ℚ) (h : ∀ b ∈ S, z * b = b * z) :
    ∀ Y ∈ SiegelModularVarieties.submoduleInProof_81 S, Y * SiegelModularVarieties.toR z = SiegelModularVarieties.toR z * Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    change SiegelModularVarieties.toR b * SiegelModularVarieties.toR z = SiegelModularVarieties.toR z * SiegelModularVarieties.toR b
    rw [← toRIdentity_2, ← toRIdentity_2, h b hb]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]

theorem inlEqMvPolynomial {𝔩 : SiegelModularVarieties.Lie g} {τ : SiegelModularVarieties.Pt g} (hs : τ ∈ SiegelModularVarieties.pNeEval g) (hspImpl : SiegelModularVarieties.MatrixMatrixCondition 𝔩)
    (hc : SiegelModularVarieties.ofRealIdentity τ ∈ SiegelModularVarieties.submoduleInProof_2 𝔩) : SiegelModularVarieties.SubSubmoduleCondition 𝔩 τ :=
  ⟨hs, hspImpl, fun A hA => ((SiegelModularVarieties.analyticAtValuationSubring g).2.2 𝔩).2.2.1 _ hc _ ((((SiegelModularVarieties.analyticAtValuationSubring g).2.2 𝔩).2.1 A).2 hA)⟩

theorem wEqZero {𝔩 : SiegelModularVarieties.Lie g} {τ : SiegelModularVarieties.Pt g} (hN : SiegelModularVarieties.SubSubmoduleCondition 𝔩 τ) {w : SiegelModularVarieties.matrixSymplecticGroup g ℚ} (hw : w ∈ 𝔩)
    (h : ∀ a ∈ 𝔩, (w * a).trace = 0) : w = 0 := by
  have h1 := (SiegelModularVarieties.submoduleInProof_102 g 𝔩 τ hN).2.1 (SiegelModularVarieties.toR w) ((((SiegelModularVarieties.analyticAtValuationSubring g).2.2 𝔩).2.1 w).2 hw)
    (supportIdentity (𝔩 : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ)) w h)
  ext i j
  have := congrArg (fun M => M i j) h1
  simpa [SiegelModularVarieties.toR] using this

theorem evalIff {ι : Type} [Fintype ι] (a : Matrix ι ι ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ A : Matrix ι ι ℤ, (d : ℚ) • a = A.map (Int.cast : ℤ → ℚ) := by
  classical
  have hd : ∀ i j, (a i j).den ∣ ∏ p : ι × ι, (a p.1 p.2).den := fun i j =>
    Finset.dvd_prod_of_mem (fun p : ι × ι => (a p.1 p.2).den) (Finset.mem_univ (i, j))
  refine ⟨∏ p : ι × ι, (a p.1 p.2).den, Finset.prod_pos fun p _ => (a p.1 p.2).den_pos,
    Matrix.of fun i j => (((∏ p : ι × ι, (a p.1 p.2).den) / (a i j).den : ℕ) : ℤ) * (a i j).num, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  have e : ((∏ p : ι × ι, (a p.1 p.2).den : ℕ) : ℚ) =
      (((∏ p : ι × ι, (a p.1 p.2).den) / (a i j).den : ℕ) : ℚ) * (a i j).den := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (hd i j)]
  rw [e, mul_assoc, mul_comm ((a i j).den : ℚ) (a i j), Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]

theorem mulEqSubring {τ : SiegelModularVarieties.Pt g} (hN : SiegelModularVarieties.SubSubmoduleCondition (SiegelModularVarieties.subDep τ) τ) (a : SiegelModularVarieties.matrixSymplecticGroup g ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ m ∈ SiegelModularVarieties.subDep τ, ∀ y ∈ SiegelModularVarieties.subDep τ, (((n : ℚ) • a - m) * y).trace = 0 := by
  have P := SiegelModularVarieties.submoduleInProof_102 g _ τ hN
  obtain ⟨N, hN'⟩ := P.2.2.1
  obtain ⟨v, hv0Impl, hvImpl⟩ := (P.2.2.2.1 N).1 hN'
  obtain ⟨d, hd, A, hA⟩ := evalIff a
  have hA' : (d : ℚ) • a = SiegelModularVarieties.derivationInProof A := hA
  obtain ⟨h1, h2⟩ := hvImpl A
  refine ⟨N * d, Nat.mul_pos hv0Impl hd, _, h1, fun y hy => ?_⟩
  rw [Nat.cast_mul, ← smul_smul, hA']
  exact h2 y hy

def zeroLocusGt (𝔥 : SiegelModularVarieties.Lie g) : Submodule ℚ (SiegelModularVarieties.matrixSymplecticGroup g ℚ) where
  carrier := {x | ∀ y ∈ 𝔥, x * y = y * x}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro y hy
    rw [Matrix.add_mul, Matrix.mul_add, ha y hy, hb y hy]
  zero_mem' := by simp
  smul_mem' := fun r x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro y hy
    rw [Matrix.smul_mul, Matrix.mul_smul, hx y hy]

theorem toSubmoduleIdentity_6 (𝔥 : SiegelModularVarieties.Lie g) : (zeroLocusGt 𝔥 : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ)) =
    ThetaFunctions.matrixInProof_96 (𝔥.toSubmodule : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ)) ((⊥ : Submodule ℚ (SiegelModularVarieties.matrixSymplecticGroup g ℚ)) : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ)) := by
  ext x
  show (∀ y ∈ 𝔥, x * y = y * x) ↔ ∀ y ∈ (𝔥.toSubmodule : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ)),
    x * y - y * x ∈ ((⊥ : Submodule ℚ (SiegelModularVarieties.matrixSymplecticGroup g ℚ)) : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ))
  simp [sub_eq_zero]

def cenImpl (𝔥 : SiegelModularVarieties.Lie g) : Submodule ℚ (SiegelModularVarieties.matrixSymplecticGroup g ℚ) := 𝔥.toSubmodule ⊓ zeroLocusGt 𝔥

def zzImpl (𝔥 : SiegelModularVarieties.Lie g) (τ : SiegelModularVarieties.Pt g) : Submodule ℚ (SiegelModularVarieties.matrixSymplecticGroup g ℚ) where
  carrier := {z | z ∈ cenImpl 𝔥 ∧ (SiegelModularVarieties.ofRealIdentity τ * SiegelModularVarieties.toR z).trace = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨add_mem ha.1 hb.1, by rw [toRIdentity_4, Matrix.mul_add, Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, by rw [toREqZero_2, Matrix.mul_zero, Matrix.trace_zero]⟩
  smul_mem' := fun r z hz =>
    ⟨Submodule.smul_mem _ r hz.1, by rw [toRIdentity_3, Matrix.mul_smul, Matrix.trace_smul, hz.2, smul_zero]⟩

theorem toREqZero {𝔥 : SiegelModularVarieties.Lie g} {τ : SiegelModularVarieties.Pt g} {z : SiegelModularVarieties.matrixSymplecticGroup g ℚ} (h : z ∈ zzImpl 𝔥 τ) :
    z ∈ 𝔥 ∧ (∀ b ∈ 𝔥, z * b = b * z) ∧ (SiegelModularVarieties.ofRealIdentity τ * SiegelModularVarieties.toR z).trace = 0 :=
  ⟨(Submodule.mem_inf.1 h.1).1, (Submodule.mem_inf.1 h.1).2, h.2⟩

def pp (U : Submodule ℚ (SiegelModularVarieties.matrixSymplecticGroup g ℚ)) : Submodule ℚ (SiegelModularVarieties.matrixSymplecticGroup g ℚ) where
  carrier := {x | ∀ y ∈ U, (x * y).trace = 0}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro y hy
    rw [Matrix.add_mul, Matrix.trace_add, ha y hy, hb y hy, add_zero]
  zero_mem' := by simp
  smul_mem' := fun r x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro y hy
    rw [Matrix.smul_mul, Matrix.trace_smul, hx y hy, smul_zero]

def aevalEqRange (𝔥 : SiegelModularVarieties.Lie g) (z : SiegelModularVarieties.matrixSymplecticGroup g ℚ) (hz : ∀ b ∈ 𝔥, z * b = b * z) : SiegelModularVarieties.Lie g where
  carrier := {x | x ∈ 𝔥 ∧ (x * z).trace = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨add_mem ha.1 hb.1, by rw [Matrix.add_mul, Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  smul_mem' := fun r x hx =>
    ⟨𝔥.smul_mem r hx.1, by rw [Matrix.smul_mul, Matrix.trace_smul, hx.2, smul_zero]⟩
  lie_mem' := fun {x y} hx hy => ⟨𝔥.lie_mem hx.1 hy.1, by
    rw [Ring.lie_def, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm y, Matrix.mul_assoc, hz y hy.1, sub_self]⟩

theorem submoduleMembership_190 {𝔥 : SiegelModularVarieties.Lie g} {τ : SiegelModularVarieties.Pt g} (hc : SiegelModularVarieties.ofRealIdentity τ ∈ SiegelModularVarieties.submoduleInProof_2 𝔥) {z : SiegelModularVarieties.matrixSymplecticGroup g ℚ}
    (hz : ∀ b ∈ 𝔥, z * b = b * z) (ht : (SiegelModularVarieties.ofRealIdentity τ * SiegelModularVarieties.toR z).trace = 0) :
    SiegelModularVarieties.ofRealIdentity τ ∈ SiegelModularVarieties.submoduleInProof_2 (aevalEqRange 𝔥 z hz) := by
  obtain ⟨T, hT⟩ := ((SiegelModularVarieties.analyticAtValuationSubring g).1 𝔥.toSubmodule).2
  have e1 : (𝔥 : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ)) = {A | ∀ B ∈ (T : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ)), (B * A).trace = 0} :=
    Set.ext hT
  have e2 : ((aevalEqRange 𝔥 z hz : SiegelModularVarieties.Lie g) : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ)) =
      {A | ∀ B ∈ insert z (T : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ)), (B * A).trace = 0} := by
    ext A
    have hA := hT A
    simp only [LieSubalgebra.mem_toSubmodule] at hA
    show (A ∈ 𝔥 ∧ (A * z).trace = 0) ↔ ∀ B ∈ insert z (T : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ)), (B * A).trace = 0
    rw [Set.forall_mem_insert, hA, Matrix.trace_mul_comm A z]
    exact and_comm
  have h1 : SiegelModularVarieties.ofRealIdentity τ ∈ SiegelModularVarieties.submoduleInProof_81 {A | ∀ B ∈ (T : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ)), (B * A).trace = 0} := by
    rw [← e1]; exact hc
  rw [(SiegelModularVarieties.analyticAtValuationSubring g).2.1] at h1
  show SiegelModularVarieties.ofRealIdentity τ ∈ SiegelModularVarieties.submoduleInProof_81 ((aevalEqRange 𝔥 z hz : SiegelModularVarieties.Lie g) : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ))
  rw [e2, (SiegelModularVarieties.analyticAtValuationSubring g).2.1, Set.forall_mem_insert]
  exact ⟨by rw [Matrix.trace_mul_comm]; exact ht, h1⟩

theorem traceEqZero_2 {𝔥 : SiegelModularVarieties.Lie g} {τ : SiegelModularVarieties.Pt g} (hs : τ ∈ SiegelModularVarieties.pNeEval g) (hc : SiegelModularVarieties.ofRealIdentity τ ∈ SiegelModularVarieties.submoduleInProof_2 𝔥) :
    ∀ x ∈ SiegelModularVarieties.subDep τ, ∀ z ∈ zzImpl 𝔥 τ, (x * z).trace = 0 := by
  intro x hx z hz
  obtain ⟨-, hzcImpl, ht⟩ := toREqZero hz
  exact (show x ∈ 𝔥 ∧ (x * z).trace = 0 from
    ((SiegelModularVarieties.submoduleIdentityLie g).2.2.2.2 τ hs).2 _ (submoduleMembership_190 hc hzcImpl ht) hx).2

theorem valueEqZero_660 {𝔥 : SiegelModularVarieties.Lie g} {τ : SiegelModularVarieties.Pt g} (hA : SiegelModularVarieties.MumfordTateBounds.SubDepLieCondition 𝔥 τ) {a : SiegelModularVarieties.matrixSymplecticGroup g ℚ} (ha : a ∈ 𝔥) :
    ∃ n : ℕ, 0 < n ∧ ∃ m ∈ SiegelModularVarieties.subDep τ, (n : ℚ) • a - m ∈ zzImpl 𝔥 τ := by
  have hs := hA.1.1
  have ModelSpecCondition := (SiegelModularVarieties.submoduleIdentityLie g).2.2.2.2 τ hs
  have hMatrixBound_9 := inlEqMvPolynomial hs ModelSpecCondition.1.2.1 ModelSpecCondition.1.2.2
  have hHDvdAlgebraMap := inlEqMvPolynomial hs hA.1.2.1 hA.1.2.2
  have le := ModelSpecCondition.2 𝔥 hA.1.2.2
  obtain ⟨n, hn, m, hm, ho⟩ := mulEqSubring hMatrixBound_9 a
  refine ⟨n, hn, m, hm, ?_⟩
  set w := (n : ℚ) • a - m with hWLeD
  clear_value w
  have hw : w ∈ 𝔥 := by rw [hWLeD]; exact sub_mem (𝔥.smul_mem _ ha) (le hm)
  have hcz : ∀ b ∈ 𝔥, w * b = b * w := fun b hb => by
    have hl : w * b - b * w ∈ 𝔥 := by
      have := 𝔥.lie_mem hw hb
      rwa [Ring.lie_def] at this
    refine sub_eq_zero.1 (wEqZero hHDvdAlgebraMap hl fun c hc => ?_)
    calc ((w * b - b * w) * c).trace = (w * (b * c - c * b)).trace := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc,
            Matrix.mul_assoc, Matrix.trace_mul_comm b, Matrix.mul_assoc]
      _ = 0 := ho _ (hA.2 b hb c hc)
  have htrImpl : (SiegelModularVarieties.ofRealIdentity τ * SiegelModularVarieties.toR w).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    exact supportIdentity (SiegelModularVarieties.subDep τ : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ)) w ho _ ModelSpecCondition.1.2.2
  show w ∈ cenImpl 𝔥 ∧ (SiegelModularVarieties.ofRealIdentity τ * SiegelModularVarieties.toR w).trace = 0
  exact ⟨Submodule.mem_inf.2 ⟨hw, (show ∀ y ∈ 𝔥, w * y = y * w from hcz)⟩, htrImpl⟩

theorem toSubmoduleIdentity_9 {𝔥 : SiegelModularVarieties.Lie g} {τ : SiegelModularVarieties.Pt g} (hA : SiegelModularVarieties.MumfordTateBounds.SubDepLieCondition 𝔥 τ) :
    SiegelModularVarieties.MumfordTateBounds.mulEqDiagonal (SiegelModularVarieties.subDep τ) = (𝔥.toSubmodule : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ)) ∩ (pp (zzImpl 𝔥 τ) : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ)) := by
  have hs := hA.1.1
  have le := ((SiegelModularVarieties.submoduleIdentityLie g).2.2.2.2 τ hs).2 𝔥 hA.1.2.2
  have d1 := traceEqZero_2 (𝔥 := 𝔥) hs hA.1.2.2
  have hHDvdAlgebraMap := inlEqMvPolynomial hs hA.1.2.1 hA.1.2.2
  ext x
  constructor
  · intro hx
    exact ⟨le hx, d1 x hx⟩
  · rintro ⟨hx, hp⟩
    have hx' : x ∈ 𝔥 := hx
    have hp' : ∀ y ∈ zzImpl 𝔥 τ, (x * y).trace = 0 := hp
    obtain ⟨n, hn, m, hm, hw⟩ := valueEqZero_660 hA hx'
    have wp : ∀ y ∈ zzImpl 𝔥 τ, (((n : ℚ) • x - m) * y).trace = 0 := fun y hy => by
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, hp' y hy,
        d1 m hm y hy, smul_zero, sub_zero]
    have finsuppStrictBound : (n : ℚ) • x - m = 0 := by
      refine wEqZero hHDvdAlgebraMap (toREqZero hw).1 fun a ha => ?_
      obtain ⟨n', hn', m', hm', hw'⟩ := valueEqZero_660 hA ha
      have h1 := wp _ hw'
      have h2 : (((n : ℚ) • x - m) * m').trace = 0 := by
        rw [Matrix.trace_mul_comm]; exact d1 m' hm' _ hw
      rw [Matrix.mul_sub, Matrix.trace_sub, h2, sub_zero, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_zero] at h1
      exact h1.resolve_left (by exact_mod_cast hn'.ne')
    have h3 : (n : ℚ) • x ∈ SiegelModularVarieties.subDep τ := by rw [sub_eq_zero.1 finsuppStrictBound]; exact hm
    have := (SiegelModularVarieties.subDep τ).smul_mem ((n : ℚ)⁻¹) h3
    rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul] at this

end TorsionPoints.P.MemToSubmoduleLieDefTheory

namespace TorsionPoints.P
open TorsionPoints.P.MemToSubmoduleLieDefTheory

theorem spanIdentity_17 (rel : MvPolynomialCardCondition) (num : PrimrecPrimrecRelCondition_2) : ContainsSpecialLinearMinpoly := by
  intro h R X τ 𝔥 hR h4 hA hX
  have hκ : Fintype.card (Fin h ⊕ Fin h) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨c1, hc1, z1Impl⟩ := ThetaFunctions.Z.submoduleExistsFunFinFinrankSpanEq (Fin h ⊕ Fin h) R hR hκ
  obtain ⟨c2, hc2Impl, z2Impl⟩ := ThetaFunctions.Z.cardMatrix_2 ThetaFunctions.residueIffSub (Fin h ⊕ Fin h) R hR hκ
  have normBoundInProof_100 : ∀ (k c Y : ℕ), c ≤ SiegelOptimalBounds.E k R → ((Y : ℝ) + 2) ^ c ≤ (finrankEqSubmodule k R Y : ℝ) := fun k c Y hc => by
    simp only [TorsionPoints.finrankEqSubmodule, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)]) hc
  have up : ∀ (a b c Y Z : ℕ), a < c → b < c → Y ≤ finrankEqSubmodule b R Z → (finrankEqSubmodule a R Y : ℝ) ≤ (finrankEqSubmodule c R Z : ℝ) :=
    fun a b c Y Z h1 h2 h3 => by exact_mod_cast num.1 a b c R Y Z hR h1 h2 h3
  have hToR_3 : ∀ a Y : ℕ, (Y : ℝ) ≤ (finrankEqSubmodule a R Y : ℝ) := fun a Y => by
    exact_mod_cast (num.2.1 a R Y hR).1
  have mono : ∀ (U : Set (SiegelModularVarieties.matrixSymplecticGroup h ℚ)) (Y Z : ℝ), 0 ≤ Y → Y ≤ Z → ThetaFunctions.MatrixDerivationCondition U Y → ThetaFunctions.MatrixDerivationCondition U Z :=
    fun U Y Z h0 h1 hs => (z2Impl Y h0).1 U Z h1 hs
  have hs := hA.1.1
  have hSubmoduleIdentity_70 : ThetaFunctions.MatrixDerivationCondition ((⊥ : Submodule ℚ (SiegelModularVarieties.matrixSymplecticGroup h ℚ)) : Set (SiegelModularVarieties.matrixSymplecticGroup h ℚ)) (X : ℝ) := fun x hx => by
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    subst hx; exact zero_mem _
  have sh : ThetaFunctions.MatrixDerivationCondition ((𝔥.toSubmodule : Submodule ℚ (SiegelModularVarieties.matrixSymplecticGroup h ℚ)) : Set (SiegelModularVarieties.matrixSymplecticGroup h ℚ)) (X : ℝ) := hX
  have hSubmoduleEqBy_63 : ThetaFunctions.MatrixDerivationCondition ((zeroLocusGt 𝔥 : Submodule ℚ (SiegelModularVarieties.matrixSymplecticGroup h ℚ)) : Set (SiegelModularVarieties.matrixSymplecticGroup h ℚ)) (finrankEqSubmodule 2 R X : ℝ) := by
    rw [toSubmoduleIdentity_6]
    exact mono _ _ _ (by positivity) (normBoundInProof_100 2 c2 X hc2Impl) ((z2Impl X (by positivity)).2.2 _ _ sh hSubmoduleIdentity_70).2.2
  have hCenEqBy : ThetaFunctions.MatrixDerivationCondition ((cenImpl 𝔥 : Submodule ℚ (SiegelModularVarieties.matrixSymplecticGroup h ℚ)) : Set (SiegelModularVarieties.matrixSymplecticGroup h ℚ)) (finrankEqSubmodule 3 R X : ℝ) := by
    have := ((z2Impl (finrankEqSubmodule 2 R X) (by positivity)).2.2 _ _ (mono _ _ _ (by positivity) (hToR_3 2 X) sh) hSubmoduleEqBy_63).2.1
    exact mono _ _ _ (by positivity)
      ((normBoundInProof_100 2 c2 _ hc2Impl).trans (up 2 2 3 _ X (by norm_num) (by norm_num) le_rfl)) this
  have mulRightInProof_3 : ThetaFunctions.MatrixDerivationCondition ((zzImpl 𝔥 τ : Submodule ℚ (SiegelModularVarieties.matrixSymplecticGroup h ℚ)) : Set (SiegelModularVarieties.matrixSymplecticGroup h ℚ)) (finrankEqSubmodule 6 R X : ℝ) := by
    have := rel h R (finrankEqSubmodule 3 R X) τ (cenImpl 𝔥) hR h4 hs (fun z hz => ⟨hA.1.2.1 z (Submodule.mem_inf.1 hz).1,
      specIdentity_2 (𝔥 : Set (SiegelModularVarieties.matrixSymplecticGroup h ℚ)) z (Submodule.mem_inf.1 hz).2 _ hA.1.2.2⟩) hCenEqBy
    exact mono _ _ _ (by positivity) (up 5 3 6 _ X (by norm_num) (by norm_num) le_rfl) this
  have hSubmoduleEqBy_40 : ThetaFunctions.MatrixDerivationCondition ((pp (zzImpl 𝔥 τ) : Submodule ℚ (SiegelModularVarieties.matrixSymplecticGroup h ℚ)) : Set (SiegelModularVarieties.matrixSymplecticGroup h ℚ)) (finrankEqSubmodule 7 R X : ℝ) := by
    have := (z1Impl (zzImpl 𝔥 τ) (finrankEqSubmodule 6 R X) (by positivity) mulRightInProof_3).1
    exact mono _ _ _ (by positivity)
      ((normBoundInProof_100 1 c1 _ hc1).trans (up 1 6 7 _ X (by norm_num) (by norm_num) le_rfl)) this
  have := ((z2Impl (finrankEqSubmodule 7 R X) (by positivity)).2.2 _ _ (mono _ _ _ (by positivity) (hToR_3 7 X) sh) hSubmoduleEqBy_40).2.1
  rw [toSubmoduleIdentity_9 hA]
  exact mono _ _ _ (by positivity)
    ((normBoundInProof_100 2 c2 _ hc2Impl).trans (up 2 7 9 _ X (by norm_num) (by norm_num) le_rfl)) this

end TorsionPoints.P

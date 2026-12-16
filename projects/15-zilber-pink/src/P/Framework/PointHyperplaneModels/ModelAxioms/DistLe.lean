module

public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.StepCondition
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubStep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DistLeCoePosTheory
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K} (c : BinaryForms.TopIntSmulSubData M)

theorem sIdentity_31 (x : M.F) : L2Filtration.PairingsCancelOnSteps c.z c.z' (c.valueNonnegPolynomialLe.mapFiltration x) := fun a => c.topIntSub (x.step a)

theorem xIdentity_69 {x : M.F} (h : L2Filtration.PairingsCancelOnSteps c.z c.z' x) : c.valueNonnegPolynomialLe.mapFiltration x = x :=
  L2Filtration.ext (funext fun a => c.sIdentity_8 (h a))

theorem posNNReal {x : M.F} {B : ℝ} (hx : L2Filtration.LowStepFtopData x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0)
    (hΛ : 2 * B ≤ Λ) : L2Filtration.PairingsCancelOnSteps c.z c.z' (x ⊞₂ Λ • c.z) := fun s => by
  have pos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  obtain ⟨lo, hi⟩ := stepBoundInProof_22 hx (Λ • c.z) s
  rw [L2Filtration.stepBoundInProof h₀] at lo hi
  have completionIdentity : (s + B) / Λ ≤ (s - B) / Λ + 1 := by
    rw [div_add_one pos.ne', div_le_div_iff_of_pos_right pos]; linarith
  refine infEqLeftSupEqLeft c.topInProof fun a => ?_
  rcases le_or_gt a ⌈(s - B) / Λ⌉ with le | gt
  · exact .inl (hi.trans ((c.int.1 _).le.trans (c.z.anti le)))
  · have : ((⌈(s - B) / Λ⌉ : ℤ) : ℝ) + 1 ≤ ⌈a⌉ := by exact_mod_cast Int.lt_ceil.2 gt
    refine .inr ((c.int.1 a).le.trans ((c.z.anti ?_).trans lo))
    linarith [Int.le_ceil ((s - B) / Λ)]

theorem fixTopEq {x : M.F} {B : ℝ} (hx : L2Filtration.LowStepFtopData x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0)
    (hΛ : 2 * B ≤ Λ) : c.valueNonnegPolynomialLe.mapFiltration x ⊞₂ Λ • c.z = x ⊞₂ Λ • c.z := by
  have hz := xIdentity_69 c c.topInProof.constSmul
  rw [← xIdentity_69 c (posNNReal c hx h₀ hΛ), antisymmMatrixBoundEq, matrixEq, hz]
  rw [matrixEq, hz, matrixIdentity_2, matrixIdentity_2, c.lawEq]

theorem boxMatrixEq (d : FiniteMassSubmoduleSystem.LaxHom M N) (hd : L2Filtration.IsOpposite (d.mapFiltration c.z) (d.mapFiltration c.z'))
    {x : M.F} {B : ℝ≥0} (hx : L2Filtration.LowStepFtopData x B) (hip : conePairing (d.mapFiltration x) (d.mapFiltration c.z) = conePairing x c.z)
    (hk : L2Filtration.PairingsCancelOnSteps (d.mapFiltration c.z) (d.mapFiltration c.z') (d.mapFiltration x)) : d.mapFiltration (c.valueNonnegPolynomialLe.mapFiltration x) = d.mapFiltration x := by
  set Λ : ℝ≥0 := 2 * B + 1
  have kin := matrixIdentity_36 d hd (sIdentity_31 c x)
  have e := congrArg d.mapFiltration (fixTopEq c hx (Λ := Λ) (by positivity) (by simp [Λ]))
  rw [antisymmMatrixBoundEq d (by rw [matrixEq, matrixIdentity_2, matrixIdentity_2, kin.2.1]),
    antisymmMatrixBoundEq d (by rw [matrixEq, matrixIdentity_2, matrixIdentity_2, hip]), matrixEq] at e
  exact (hd.smul Λ).equivEqZero (hd.smulStepCondition kin.1 Λ) (hd.smulStepCondition hk Λ) e

theorem clipStepConditionEq (d : FiniteMassSubmoduleSystem.LaxHom M N) (hd : L2Filtration.IsOpposite (d.mapFiltration c.z) (d.mapFiltration c.z')) {x : M.F}
    (hip : conePairing (d.mapFiltration x) (d.mapFiltration c.z) ≤ conePairing x c.z)
    (hk : L2Filtration.PairingsCancelOnSteps (d.mapFiltration c.z) (d.mapFiltration c.z') (d.mapFiltration x)) : d.mapFiltration (c.valueNonnegPolynomialLe.mapFiltration x) = d.mapFiltration x := by
  have lim : Tendsto (fun n : ℕ => x.truncate n) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm] using L2Filtration.tendstoGtDist_2 x)
  have e (n : ℕ) : d.mapFiltration (c.valueNonnegPolynomialLe.mapFiltration (x.truncate n)) = d.mapFiltration (x.truncate n) := by
    have hs := stepCondition_12 (n : ℝ≥0) x
    refine boxMatrixEq c d hd (L2Filtration.lowIteEqLeft x n) ?_ ((hs.valueNonnegPolynomialLe d).comapBound hd hk)
    rw [matrixIdentity, hs.lawEq d (by rwa [matrixIdentity, matrixIdentity c.z]), matrixIdentity]
  have l₁ := (((lipschitzWithInProof_3 d).continuous.comp (lipschitzWithInProof_3 c.valueNonnegPolynomialLe).continuous).tendsto x).comp lim
  exact tendsto_nhds_unique (l₁.congr e) (((lipschitzWithInProof_3 d).continuous.tendsto x).comp lim)

theorem appIdentity_33 {G : Type} [Group G] (a : Action G M) (g : G) (h : a.smul g c.z = c.z)
    (h' : a.smul g c.z' = c.z') (ι : Type) [Fintype ι] (S : M.Sub ι) :
    c.valueNonnegPolynomialLe.app ι ((a.hom g).app ι S) = (a.hom g).app ι (c.valueNonnegPolynomialLe.app ι S) := by
  have morSubalgebraEndGt (A : M.Sub Unit) : (a.hom g).app ι (BinaryForms.piSubspace fun _ : ι => A) =
      BinaryForms.piSubspace fun _ => (a.hom g).app Unit A := by
    rw [BinaryForms.piSubspace, BinaryForms.piSubspace, ← SubmoduleSystem.Action.appIdentity_26, OrderIso.map_iInf]
    exact iInf_congr fun j => (a.hom g).app_comap _ _
  have hz (m : ℝ) : (a.hom g).app Unit (c.z.step m) = c.z.step m := congrArg (L2Filtration.step · m) h
  have hz' (m : ℝ) : (a.hom g).app Unit (c.z'.step m) = c.z'.step m := congrArg (L2Filtration.step · m) h'
  show c.subInProof_27 ι _ = a.toAction.subInProof_109 g ι (c.subInProof_27 ι S)
  simp only [BinaryForms.TopIntSmulSubData.subInProof_27, OrderIso.map_iSup, OrderIso.map_inf, OrderIso.map_sup,
    SubmoduleSystem.Action.appIdentity_26, morSubalgebraEndGt, hz, hz']

structure ZIdentityComapBoundClipData (b b' : M.F) (k : ℕ) (c : BinaryForms.TopIntSmulSubData M) : Prop where
  z : c.z = BinaryForms.roundedTruncation (k * k) ((k : ℝ≥0) • b)
  comapBound : ∀ x, L2Filtration.PairingsCancelOnSteps b b' x → L2Filtration.PairingsCancelOnSteps c.z c.z' x

theorem existsComapBoundInvInv {b b' : M.F} (h : L2Filtration.IsOpposite b b') {k : ℕ} (hk : k ≠ 0) :
    ∃ c, ZIdentityComapBoundClipData b b' k c := by
  obtain ⟨c, -, hz, hk'⟩ := BinaryForms.cellIff h (inv_ne_zero (Nat.cast_ne_zero.2 hk)) 0 (k * k)
  exact ⟨c, by rw [hz, inv_inv, L2Filtration.natAbsEqX], fun x hx a => hk' _ (hx a)⟩

private theorem supportMonomialIdentity_28 {x : M.F} {y : N.F} (f : M.Sub Unit → N.Sub Unit) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (h : ∀ a, y.step a = f (x.step a)) (R : ℕ) (a : ℝ) :
    (BinaryForms.roundedTruncation R y).step a = f ((BinaryForms.roundedTruncation R x).step a) := by
  simp only [BinaryForms.roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity, h]
  split_ifs <;> simp [ht, hb]

theorem zIdentityIdentity_5 (d : FiniteMassSubmoduleSystem.LaxHom M N) (R : ℕ) (x : M.F) :
    d.mapFiltration (BinaryForms.roundedTruncation R x) = BinaryForms.roundedTruncation R (d.mapFiltration x) :=
  L2Filtration.ext (funext fun a => (supportMonomialIdentity_28 _ (d.app_top Unit) d.subEqBot_9 (fun _ => rfl) R a).symm)

namespace ZIdentityComapBoundClipData
variable {c} {b b' : M.F} {k : ℕ} (hc : ZIdentityComapBoundClipData b b' k c) (h : L2Filtration.IsOpposite b b') (hk : k ≠ 0)
include hc hk

theorem subInProof_65 : StepCondition_7 c.z b := fun a => by
  rw [hc.z]
  simp only [BinaryForms.roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, L2Filtration.stepBoundInProof (Nat.cast_ne_zero.2 hk) b _⟩), .inr (.inl rfl)]

theorem filterLeDist : dist ((k : ℝ≥0)⁻¹ • c.z) b ≤ √M.mass / k + dist b (b.truncate k) := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  have isOpenMemTarget : dist ((k : ℝ≥0)⁻¹ • c.z) (b.truncate k) ≤ √M.mass / k := by
    rw [← inv_smul_smul₀ hk' (b.truncate k), RadialMetricAction.distIdentity, hc.z, BinaryForms.roundedTruncation, Nat.cast_mul,
      mulIdentity_191 hk', dist_comm, div_eq_inv_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left ((L2Filtration.distLeMul one_pos _).trans_eq (one_mul _))
      (by positivity)
  linarith [dist_triangle ((k : ℝ≥0)⁻¹ • c.z) (b.truncate k) b, dist_comm b (b.truncate k)]

omit hk in
include h in
theorem comapBoundZeroLeOneLe : L2Filtration.PairingsCancelOnSteps b b' c.z ∧ L2Filtration.PairingsCancelOnSteps b b' c.z' :=
  matrixNonposMatrixIdentity h c.topInProof (hc.comapBound b h.constSmul) (hc.comapBound b' h.constSmulConst)

omit hk in
include h in
theorem dist_le' : dist ((k : ℝ≥0)⁻¹ • c.z') b' = dist ((k : ℝ≥0)⁻¹ • c.z) b :=
  distIdentity_75 h (c.topInProof.smul _) (h.smulStep (hc.comapBoundZeroLeOneLe h).2 _)
    (c.topInProof.smulStepCondition (hc.comapBound b h.constSmul) _)

theorem valueNonnegPolynomialLe (d : FiniteMassSubmoduleSystem.LaxHom M N) (hd : L2Filtration.IsOpposite (d.mapFiltration b) (d.mapFiltration b')) :
    ∃ e, ZIdentityComapBoundClipData (d.mapFiltration b) (d.mapFiltration b') k e ∧ e.z = d.mapFiltration c.z ∧ e.z' = d.mapFiltration c.z' := by
  have mulLeCast := matrixIdentity_36 d hd (hc.comapBoundZeroLeOneLe (matrixIdentityMatrixBound d hd)).2
  obtain ⟨e, he⟩ := existsComapBoundInvInv hd hk
  have ez : e.z = d.mapFiltration c.z := by rw [he.z, hc.z, zIdentityIdentity_5, matrixEq]
  refine ⟨e, he, ez, (wIdentity_10 e.topInProof ?_ (he.comapBound _ mulLeCast.1)).symm⟩
  rw [ez]
  exact matrixIdentity_124 d c.topInProof (by rw [matrixIdentity, (hc.subInProof_65 hk).lawEq d mulLeCast.2.1.le, matrixIdentity])

theorem clipStepConditionEq (d : FiniteMassSubmoduleSystem.LaxHom M N) (hd : L2Filtration.IsOpposite (d.mapFiltration b) (d.mapFiltration b')) {x : M.F}
    (hip : conePairing (d.mapFiltration x) (d.mapFiltration b) ≤ conePairing x b) (hx : L2Filtration.PairingsCancelOnSteps (d.mapFiltration b) (d.mapFiltration b') (d.mapFiltration x)) :
    d.mapFiltration (c.valueNonnegPolynomialLe.mapFiltration x) = d.mapFiltration x := by
  obtain ⟨e, he, ez, hBp⟩ := hc.valueNonnegPolynomialLe hk d hd
  have ho := e.topInProof
  have hk' := he.comapBound _ hx
  rw [ez, hBp] at ho hk'
  exact DistLeCoePosTheory.clipStepConditionEq c d ho ((hc.subInProof_65 hk).lawEq d hip).le hk'

omit hk in
include h in
theorem isLocalRingIdentity {G : Type} [Group G] (a : Action G M) (g : G) (hb : a.smul g b = b)
    (hb' : a.smul g b' = b') : a.smul g c.z = c.z ∧ a.smul g c.z' = c.z' := by
  have cardFactorial : a.smul g ((k : ℝ≥0) • b) = (k : ℝ≥0) • b := by
    rw [Action.smul, coneIdentity_2, ← Action.smul, hb]
  have hz : a.smul g c.z = c.z := by
    rw [hc.z]
    exact L2Filtration.ext (funext fun s => (supportMonomialIdentity_28 _ (SubmoduleSystem.Hom.appEqTop _) (SubmoduleSystem.Hom.appEqBot _)
      (fun t => (congrArg (L2Filtration.step · t) cardFactorial).symm) _ s).symm)
  have hw := (coneInProof_4 (a.hom g) (a.rank_hom_app g Unit)).2 (hc.comapBoundZeroLeOneLe h).2
  rw [← Action.smul, ← Action.smul, ← Action.smul, hb, hb'] at hw
  refine ⟨hz, wIdentity_10 c.topInProof ?_ (hc.comapBound _ hw)⟩
  rw [← hz]
  exact (coneInProof_5 (a.hom g) (a.rank_hom_app g Unit)).2 c.topInProof

end ZIdentityComapBoundClipData

end ArithmeticProofFramework.ResidueGeometry.DistLeCoePosTheory

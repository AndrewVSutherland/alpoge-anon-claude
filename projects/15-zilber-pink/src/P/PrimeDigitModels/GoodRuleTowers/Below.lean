module
public import P.PrimeDigitModels.GoodRuleTowers.WindowRange
public import P.PrimeDigitModels.GoodRuleTowers.LeShift
import P.PrimeDigitModels.GoodRuleTowers.AddMem
import P.PrimeDigitModels.GoodRuleTowers.EqvZMod
import all P.PrimeDigitModels.GoodRuleTowers.HGToNNReal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.EqvHjTheory
open _root_.ArithmeticProofFramework
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

def lowInProof_3 (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
def low (D : PrimeDigitModel W) (n : ℕ) (γ : ℝ → ℝ≥0) (j : ℕ) : PrimePowerFiltrationRule W n := digitFiltration D n (lowInProof_3 γ j)

theorem lowInProof_4 {γ : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (j i : ℕ) : IsBoundedWeight p (lowInProof_3 γ j i) := by
  unfold lowInProof_3
  split_ifs
  exacts [h, IsDenseHjTheory.constMeasure]

omit [Fact p.Prime] in
private theorem lowEqMin (γ γ' : ℝ → ℝ≥0) (j j' i : ℕ) (μ : ℝ) :
    (lowInProof_3 γ j i μ * lowInProof_3 γ' j' i μ : ℝ) = if i < min j j' then (γ μ * γ' μ : ℝ) else 0 := by
  simp only [lowInProof_3, lt_min_iff]
  split_ifs <;> simp_all

variable {D : PrimeDigitModel W} [W.IsDense] {E : MixedSampleSpace → ZMod (p ^ n)}

theorem matrixEqMin_2 (hp : 7 ≤ p) (hE : IsUniformLocal E) {γ γ' : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ')
    (hj : j ≤ n) :
    conePairing (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * weightInner p γ γ' := by
  have hm : min j j' ≤ n := (min_le_left j j').trans hj
  have z : ∑ i ∈ Finset.Ico (min j j') n, ∫ μ, (lowInProof_3 γ j i μ * lowInProof_3 γ' j' i μ : ℝ) ∂logMeasure p = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [lowEqMin, (Finset.mem_Ico.1 hi).1.not_gt, ↓reduceIte, integral_zero]
  rw [low, low, (spanRangeIdentity (lowInProof_4 h j) (lowInProof_4 h' j') 1 hE).2.2, D.measureIdentity_2 (by omega),
    ← Finset.sum_range_add_sum_Ico _ hm, z, add_zero,
    Finset.sum_congr rfl (g := fun _ => weightInner p γ γ') fun i hi => by
      simp only [lowEqMin, Finset.mem_range.1 hi, ↓reduceIte, weightInner],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem lamEqFinrankIdentity (D : PrimeDigitModel W) (hE : IsUniformLocal E) :
    ∃ hyInProof_2, L2Filtration.IsOpposite (truncEntropySum W n E) hyInProof_2 ∧ ∀ y ∈ IsDenseHjTheory.spanRange_7 D E, L2Filtration.PairingsCancelOnSteps (truncEntropySum W n E) hyInProof_2 y := by
  obtain ⟨B, hB⟩ := hE.existsIndRangeIdentity
  obtain ⟨topInProof, -, -, comapBound, -⟩ := matrixSpanRange (D := D) hE hB
  exact ⟨_, topInProof, fun _ ⟨γ, hγ, e⟩ => e ▸ comapBound γ hγ⟩

omit [W.IsDense] in
theorem lowMembership {γ : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (j : ℕ) : low D n γ j E ∈ IsDenseHjTheory.spanRange_7 D E :=
  ⟨lowInProof_3 γ j, lowInProof_4 h j, rfl⟩

section One
variable (h : ResidueGeometry.IsAdmissibleWindow p η l) (L : GoodRuleTower D η l)
include h
theorem matrixLow_2 (hj : j ≤ n) (hE : IsUniformLocal E) :
    IsAsymptotic (truncEntropySum W n E) ((L.G j).up n E) (low D n (windowIndicator η l) j E) :=
  ((L.good j).matrixGtIndicatorBase h hj).2.2.2.2.2 E hE

theorem powEqMul_10 (hj : j ≤ n) (hE : IsUniformLocal E) : radius ((L.G j).up n E) ^ 2 = j * windowMass η :=
  (L.good j).powEqFinrank h (PrimeCharPCondition_3.polynomialIdentity_4 hj hE)

theorem matrixNonneg_4 (hj : j ≤ n) (hE : IsUniformLocal E) {u : W.M.F} (hu : IsFixedByStabilizer E u) :
    0 ≤ conePairing ((L.G j).up n E) u :=
  matrixNonneg ((L.good j).matrixGtIndicatorBase h hj).1 ((L.good j).matrixGtIndicatorBase h hj).2.1 hE (hu.impMono hE.1)

theorem mulLeMatrix_8 (hj : j ≤ n) (hE : IsUniformLocal E) {y : PrimePowerFiltrationRule W n} (hy : Eqv y) (le : Le ((L.G j).up n) y) :
    j * windowMass η ≤ conePairing ((L.G j).up n E) (y E) := by
  obtain ⟨eqvRefl, -, succHG, -⟩ := (L.good j).matrixGtIndicatorBase h hj
  simpa only [Function.id_comp, zero_mul, sub_zero, powEqMul_10 h L hj hE] using
    powLeMatrix (δ := 0) eqvRefl (ϱ := 1) (by simpa only [one_smul] using succHG) hE.1
      (f := id) hE (hy.aevalEqU hE) ((iffHEIndepIff.1 (valuationIffComap.1 le)) E hE)

theorem submoduleZMod_61 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    IsDenseHjTheory.LeShift ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (IsDenseHjTheory.submoduleIff_11.2 (GoodRuleTower.xLePow_3 h L hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    refine fun E E' hEImpl => ?_
    simpa using PrimeCharPCondition_3.valueEqExp h (L.good j') hj hG' hEImpl

end One

section Two
variable (h : ResidueGeometry.IsAdmissibleWindow p η l) (h' : ResidueGeometry.IsAdmissibleWindow p η' l') (L : GoodRuleTower D η l)
  (L' : GoodRuleTower D η' l')
include h h'
theorem matrixLeMin (hj : j ≤ n) (hj' : j' ≤ n) (hE : IsUniformLocal E) :
    conePairing ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * weightInner p (windowIndicator η l) (windowIndicator η' l') := by
  obtain ⟨hyInProof_2, topInProof, comapBound⟩ := lamEqFinrankIdentity D hE
  rw [← matrixEqMin_2 (D := D) h.seven_le hE (indicatorBase_2 η l) (indicatorBase_2 η' l') hj]
  exact (matrixInProof_107 topInProof (comapBound _ (lowMembership (indicatorBase_2 η l) j))
    (comapBound _ (lowMembership (indicatorBase_2 η' l') j')) (matrixLow_2 h L hj hE) (matrixLow_2 h' L' hj' hE)).1

theorem mulLeMatrix_9 (sub : window η' l' ⊆ window η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : IsUniformLocal E) :
    j * windowMass η' ≤ conePairing ((L'.G j).up n E) ((L.G j').up n E) := by
  have r := (L.good j').matrixGtIndicatorBase h hj'
  refine mulLeMatrix_8 h' L' (hj.trans hj') hE r.1.eqv
    (Le.trans ?_ ((L'.good j').matrixGtIndicatorBase h' hj').1 r.1.eqv
    (GoodRuleTower.xLePow_3 h' L' hj hj') (PrimeCharPCondition_3.xLePow_3 hj' (ArithmeticProofFramework.PrimePowerModules.add_memInProof h h' sub L L' j')))
  exact ((L'.good j).matrixGtIndicatorBase h' (hj.trans hj')).1.eqv

end Two

omit [Fact p.Prime] in
theorem valuePos_9 (h : ResidueGeometry.IsAdmissibleWindow p η l) : 0 < lo η l := by
  rw [lo]; nlinarith [h.eta_lt, h.expLeY]

omit [Fact p.Prime] in
theorem iooIooSubsetIooIffLt (h : ResidueGeometry.IsAdmissibleWindow p η l) : lo η l < hiEnd η l := by
  rw [lo, hiEnd]; nlinarith [h.eta_pos, h.expLeY]

omit [Fact p.Prime] in
theorem xMemSpan (h : ResidueGeometry.IsAdmissibleWindow p η l) : 5 * hiEnd η l < 6 * lo η l := by
  rw [lo, hiEnd]; nlinarith [h.eta_lt, h.expLeY]

omit [Fact p.Prime] in
theorem logIdentity_42 (h : ResidueGeometry.IsAdmissibleWindow p η l) : windowMass η = Real.log (hiEnd η l) - Real.log (lo η l) := by
  rw [← Real.log_div (valuePos_9 h |>.trans (iooIooSubsetIooIffLt h)).ne' (valuePos_9 h).ne', windowMass, hiEnd, lo,
    mul_div_mul_left _ _ (by linarith [h.expLeY] : (0 : ℝ) < l).ne']

omit [Fact p.Prime] in
theorem mulEqIoo (η l η' l' μ : ℝ) : (windowIndicator η l μ * windowIndicator η' l' μ : ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (hiEnd η l) (hiEnd η' l'))).indicator 1 μ := by
  simp only [windowIndicator, window, Set.indicator_apply, Set.mem_Ioo, max_lt_iff, lt_min_iff]
  split_ifs <;> simp_all

theorem valueEqZero_249 (h : min (hiEnd η l) (hiEnd η' l') ≤ max (lo η l) (lo η' l')) :
    weightInner p (windowIndicator η l) (windowIndicator η' l') = 0 := by
  simp only [weightInner, mulEqIoo, Set.Ioo_eq_empty_of_le h, Set.indicator_empty, integral_zero]

theorem integralCongrAeOfForallEq (h : ResidueGeometry.IsAdmissibleWindow p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : hiEnd η'' l'' = min (hiEnd η l) (hiEnd η' l')) : weightInner p (windowIndicator η l) (windowIndicator η' l') = windowMass η'' := by
  rw [weightInner, ← h.indicatorBaseIdentity.1]
  congr 1
  funext μ
  rw [mulEqIoo, ← a, ← b]
  simp only [windowIndicator, window, Set.indicator_apply]
  split_ifs <;> simp

theorem symEqElim (h : ResidueGeometry.IsAdmissibleWindow p η l) (h' : ResidueGeometry.IsAdmissibleWindow p η' l')
    (h'' : ResidueGeometry.IsAdmissibleWindow p η'' l'') (L : GoodRuleTower D η l) (L' : GoodRuleTower D η' l')
    (L'' : GoodRuleTower D η'' l'') (a : lo η' l' = lo η l) (b : hiEnd η' l' = lo η'' l'')
    (c : hiEnd η'' l'' = hiEnd η l) (hj : j ≤ n) (hE : IsUniformLocal E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have s' :=
    mulLeMatrix_9 h h' L L' (Set.Ioo_subset_Ioo a.ge (by linarith [iooIooSubsetIooIffLt h''])) le_rfl hj hE
  have s'' :=
    mulLeMatrix_9 h h'' L L'' (Set.Ioo_subset_Ioo (by linarith [iooIooSubsetIooIffLt h']) c.le) le_rfl hj hE
  have x := matrixLeMin h' h'' L' L'' hj hj hE
  rw [valueEqZero_249 (by rw [b]; exact (min_le_left _ _).trans (le_max_right _ _)), mul_zero] at x
  have w : (j : ℝ) * windowMass η = j * windowMass η' + j * windowMass η'' := by
    rw [logIdentity_42 h, logIdentity_42 h', logIdentity_42 h'', a, b, c]; ring
  have d := integrableOnEqIoi ((L.G j).up n E) ((L'.G j).up n E ⊞₂ (L''.G j).up n E)
  rw [powEqMatrix, powEqMul_10 h L hj hE, powEqMul_10 h' L' hj hE, powEqMul_10 h'' L'' hj hE] at d
  have powBoundCastInjective := matrixBound ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  rw [matrixIdentity _ ((L'.G j).up n E), matrixIdentity _ ((L''.G j).up n E)] at powBoundCastInjective
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))))
  linarith

variable (D) in
theorem isAlgebraicGt (h : ResidueGeometry.IsAdmissibleWindow p η l) (hI : window η l ⊆ windowRange p) {a b : ℝ} (ha : lo η l ≤ a)
    (hab : a < b) (hb : b ≤ hiEnd η l) :
    ∃ η' l', ResidueGeometry.IsAdmissibleWindow p η' l' ∧ lo η' l' = a ∧ hiEnd η' l' = b ∧ Nonempty (GoodRuleTower D η' l') := by
  obtain ⟨h2, hp⟩ := (Set.Ioo_subset_Ioo_iff (iooIooSubsetIooIffLt h)).1 hI
  obtain ⟨η', l', h', e, e'⟩ :=
    existsPosFieldSimp h.seven_le (by linarith) hab (by linarith) (by linarith [xMemSpan h])
  exact ⟨η', l', h', e, e', strictMonoEqUniv h'⟩

def BelowInProof (L' : GoodRuleTower D η' l') (L : GoodRuleTower D η l) : Prop :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : MixedSampleSpace → ZMod (p ^ n)⦄, IsUniformLocal E → ∀ ⦃u : W.M.F⦄, IsFixedByStabilizer E u →
    conePairing u ((L'.G j).up n E) ≤ conePairing u ((L.G j).up n E)

theorem belowL (h : ResidueGeometry.IsAdmissibleWindow p η l) (h' : ResidueGeometry.IsAdmissibleWindow p η' l')
    (h'' : ResidueGeometry.IsAdmissibleWindow p η'' l'') (L : GoodRuleTower D η l) (L' : GoodRuleTower D η' l')
    (L'' : GoodRuleTower D η'' l'') (a : lo η' l' = lo η l) (b : hiEnd η' l' = lo η'' l'')
    (c : hiEnd η'' l'' = hiEnd η l) : BelowInProof L' L ∧ BelowInProof L'' L := by
  refine ⟨fun n j hj E hE u hu => ?_, fun n j hj E hE u hu => ?_⟩ <;>
    rw [symEqElim h h' h'' L L' L'' a b c hj hE] <;>
    linarith [matrixBound u ((L'.G j).up n E) ((L''.G j).up n E), matrixNonneg_4 h'' L'' hj hE hu,
      matrixNonneg_4 h' L' hj hE hu, matrixIdentity u ((L''.G j).up n E), matrixIdentity u ((L'.G j).up n E)]

theorem differentiableAtIdentity (h : ResidueGeometry.IsAdmissibleWindow p η l) (hI : window η l ⊆ windowRange p) (L : GoodRuleTower D η l) {a : ℝ}
    (ha : lo η l ≤ a) (hb : a < hiEnd η l) :
    ∃ η' l', ResidueGeometry.IsAdmissibleWindow p η' l' ∧ lo η' l' = a ∧ hiEnd η' l' = hiEnd η l ∧
      ∃ L' : GoodRuleTower D η' l', BelowInProof L' L := by
  rcases ha.eq_or_lt with rfl | ha
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := isAlgebraicGt D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := isAlgebraicGt D h hI ha.le hb le_rfl
  exact ⟨η₂, l₂, h₂, e₂, f₂, L₂, (belowL h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).2⟩

theorem vIdentity_11 (h : ResidueGeometry.IsAdmissibleWindow p η l) (hI : window η l ⊆ windowRange p) (L : GoodRuleTower D η l) {b : ℝ}
    (ha : lo η l < b) (hb : b ≤ hiEnd η l) :
    ∃ η' l', ResidueGeometry.IsAdmissibleWindow p η' l' ∧ lo η' l' = lo η l ∧ hiEnd η' l' = b ∧
      ∃ L' : GoodRuleTower D η' l', BelowInProof L' L := by
  rcases hb.eq_or_lt with rfl | hb
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := isAlgebraicGt D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := isAlgebraicGt D h hI ha.le hb le_rfl
  exact ⟨η₁, l₁, h₁, e₁, f₁, L₁, (belowL h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).1⟩

theorem mulLeMatrix_6 (h : ResidueGeometry.IsAdmissibleWindow p η l) (h' : ResidueGeometry.IsAdmissibleWindow p η' l') (hI : window η l ⊆ windowRange p)
    (L : GoodRuleTower D η l) (L' : GoodRuleTower D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : IsUniformLocal E) :
    j * weightInner p (windowIndicator η l) (windowIndicator η' l') ≤ conePairing ((L.G j).up n E) ((L'.G j').up n E) := by
  have hu := ((L'.good j').matrixGtIndicatorBase h' hj').1.eqv.aevalEqU hE
  by_cases hd : min (hiEnd η l) (hiEnd η' l') ≤ max (lo η l) (lo η' l')
  · rw [valueEqZero_249 hd, mul_zero]
    exact matrixNonneg_4 h L (hj.trans hj') hE hu
  push Not at hd
  obtain ⟨η₁, l₁, h₁, e₁, f₁, L₁, b₁⟩ :=
    differentiableAtIdentity h hI L (le_max_left _ _) (hd.trans_le (min_le_left _ _))
  have s₁ : window η₁ l₁ ⊆ window η l := Set.Ioo_subset_Ioo (e₁ ▸ le_max_left _ _) f₁.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, L₂, b₂⟩ :=
    vIdentity_11 h₁ (s₁.trans hI) L₁ (e₁ ▸ hd) (f₁ ▸ min_le_left _ _)
  have s := mulLeMatrix_9 h' h₂ L' L₂
    (Set.Ioo_subset_Ioo (e₂.trans e₁ ▸ le_max_right _ _) (f₂ ▸ min_le_right _ _)) hj hj' hE
  rw [integralCongrAeOfForallEq h₂ (e₂.trans e₁) f₂, matrixIdentity]
  exact (s.trans_eq (matrixIdentity _ _)).trans ((b₂ (hj.trans hj') hE hu).trans (b₁ (hj.trans hj') hE hu))

omit [W.IsDense] in
theorem mulCommFilterEq (γ γ' : ℝ → ℝ≥0) : weightInner p γ γ' = weightInner p γ' γ := by
  simp only [weightInner, mul_comm]

theorem matrixEqMin_4 (h : ResidueGeometry.IsAdmissibleWindow p η l) (h' : ResidueGeometry.IsAdmissibleWindow p η' l') (hI : window η l ⊆ windowRange p)
    (hI' : window η' l' ⊆ windowRange p) (L : GoodRuleTower D η l) (L' : GoodRuleTower D η' l') (hj : j ≤ n) (hj' : j' ≤ n)
    (hE : IsUniformLocal E) :
    conePairing ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * weightInner p (windowIndicator η l) (windowIndicator η' l') := by
  refine le_antisymm (matrixLeMin h h' L L' hj hj' hE) ?_
  rcases le_total j j' with hjj | hjj
  · rw [min_eq_left hjj]
    exact mulLeMatrix_6 h h' hI L L' hjj hj' hE
  · rw [min_eq_right hjj, matrixIdentity, mulCommFilterEq]
    exact mulLeMatrix_6 h' h hI' L' L hjj hj hE

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.EqvHjTheory

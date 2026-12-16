import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTupleCondition
import P.NumberFieldHouses.EffectiveCurveHeights.IntermediateFieldBound
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

namespace ContainsSpecialLinearNumberField

section TotalDegreeTopCondition
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (idealMvPowerSeries K dep)}

theorem depBound_3 (h : x ≤ y) : submoduleDep p dep K ω x ≤ submoduleDep p dep K ω y :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h
theorem depBound_13 : submoduleDep p dep K ω x * submoduleDep p dep K ω y ≤ submoduleDep p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => mulMemDep h h'
theorem powLeDep (h : S ≤ submoduleDep p dep K ω x) (b : ℕ) : S ^ b ≤ submoduleDep p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using powMemDep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans depBound_13
theorem powLeDep_2 (h : S ≤ submoduleDep_3 p dep K ω x) (b : ℕ) : S ^ b ≤ submoduleDep_3 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using powMemDep_5 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => mulMemDep_4 h h')

theorem iteratedPreimage (e f : ℕ) : (S * submoduleDep p dep K ω x) ^ e * submoduleDep p dep K ω y ^ f ≤ S ^ e * submoduleDep p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl ((mul_le_mul' (powLeDep le_rfl e) (powLeDep le_rfl f)).trans depBound_13)

theorem powerSeriesExpand {E b c : ℕ} (h : S ≤ submoduleDep p dep K ω y) (h' : S' ≤ submoduleDep p dep K ω y) (h'' : S'' ≤ submoduleDep p dep K ω y)
    (z₁ : S ^ E * submoduleDep p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * submoduleDep p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * submoduleDep p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * submoduleDep p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (idealMvPowerSeries K dep)}, T ≤ submoduleDep p dep K ω y → T * submoduleDep p dep K ω x ≤ submoduleDep p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans depBound_13
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (powBoundInProof_246 (sup_le (w h) (w h')) (w h'') _ _).trans (sup_le ?_ ((iteratedPreimage _ _).trans z₃))
  refine (mul_le_mul' (powBoundInProof_246 (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((iteratedPreimage _ _).trans z₁) ((iteratedPreimage _ _).trans z₂)
end TotalDegreeTopCondition

section CompletionCondition
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n}

theorem nullIdentity (j : ℕ) : null p _ n k r τ γ U (j + 1) = null p _ n k r τ γ U j ⊔ submoduleSubfield_8 p n k r τ γ U j := rfl
theorem infLeLeftNullLe (j : ℕ) : submoduleSubfield_8 p n k r τ γ U j ≤ submoduleDep p _ _ 1 k := inf_le_left.trans inf_le_left
theorem nullBound_3 (j : ℕ) : null p _ n k r τ γ U j ≤ submoduleDep p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => rw [nullIdentity]; exact sup_le ih (infLeLeftNullLe j)

theorem nullLeZ (m : ℕ → ℕ) {Z : Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, submoduleSubfield_8 p n k r τ γ U j ^ m j *
      submoduleDep p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * submoduleDep p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [nullIdentity]
    refine (mul_le_mul' (powBoundInProof_246 (nullBound_3 i) (infLeLeftNullLe i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    refine sup_le ?_ ?_
    · refine (mul_le_mul' le_rfl ((mul_le_mul' (powLeDep le_rfl _) le_rfl).trans depBound_13)).trans (ih _ fun j hj => ?_)
      refine le_trans (mul_le_mul' le_rfl (depBound_3 (le_of_eq ?_))) (h j (by omega))
      push_cast
      ring
    · refine le_trans (mul_le_mul' le_rfl (((mul_le_mul' (powLeDep le_rfl _) le_rfl).trans depBound_13).trans
        (depBound_3 ?_))) (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith
end CompletionCondition

section CMFieldPropertiesImpl
variable {L V : Type} [Fintype L] [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → ℤ)

def submoduleSubfield (w : submoduleInProof_6 (IhCases L V)) : Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep) :=
  (submoduleSubmodule_3 p dep N y w).map (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype
variable {p dep N y}
theorem submoduleSubfieldIffDep {w : submoduleInProof_6 (IhCases L V)} {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep} : Q ∈ submoduleSubfield p dep N y w ↔
    ∃ h : Q ∈ submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N, (⟨Q, h⟩ : submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N) ∈ submoduleSubmodule_3 p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩
theorem submoduleSubfieldIdentity_2 (w w' : submoduleInProof_6 (IhCases L V)) : submoduleSubfield p dep N y (w ⊓ w') = submoduleSubfield p dep N y w ⊔ submoduleSubfield p dep N y w' :=
  Submodule.map_sup _ _ _
theorem qMemSubmoduleSubfield_2 {w : submoduleInProof_6 (IhCases L V)} {l : List (submoduleInProof_6 (IhCases L V))} {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep}
    (h : Q ∈ submoduleSubfield p dep N y w) (hl : ∀ x ∈ l, Q ∈ submoduleSubfield p dep N y x) : Q ∈ submoduleSubfield p dep N y (.submoduleInProof_45 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := submoduleSubfieldIffDep.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := submoduleSubfieldIffDep.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact submoduleSubfieldIffDep.2 ⟨h1, h2, h3⟩
end CMFieldPropertiesImpl

section depInProof_151
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem supIdentity_3 {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n} {x : ℝ} :
    supIdentity (κ := κ) (φ := φ) (s := s) p n Q ∈ submoduleDep p (subgroupInProof_11 ι κ φ n s) _ 1 x ↔ Q ∈ submoduleDep p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = subgroupInProof_11 ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => depIffSupport.2 fun a ha => ?_, fun hQ => SigDepTheory.renameMemSubmoduleDep h (ω := 1) hQ⟩
  have inj : Function.Injective (elimInrSubgroup (ι := ι) (κ := κ) (φ := φ) (s := s) n) := fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : subgroupInProof ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n v).1.2 = (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := depIffSupport.1 hQ (Finsupp.mapDomain (elimInrSubgroup n) a) (by
    rw [supIdentity, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (SigDepTheory.finsuppIdentity_5 h 1 a).symm.trans_le this

theorem memFilterMemUnivLe {i j : Fin s} (h : j ≤ i) (l : subgroupInProof ι κ φ s) : valuationLtOne_2 (subgroupInProof_10 κ j) l ≤ valuationLtOne_2 (subgroupInProof_10 κ i) l := by
  have sub : l ∈ subgroupInProof_10 (ι := ι) (φ := φ) κ j → l ∈ subgroupInProof_10 (ι := ι) (φ := φ) κ i := by
    simp only [subgroupInProof_10, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold valuationLtOne_2
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

theorem submoduleSubfieldBound_2 {N : ℝ} {y : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ} (x : CardZModCondition ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : submoduleSubfield p (subgroupInProof_11 ι κ φ n s) N y (subgroupElim κ n x j) ≤ submoduleSubfield p (subgroupInProof_11 ι κ φ n s) N y (subgroupElim_3 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [subgroupElim_3, dif_pos j.2, submoduleSubfieldIdentity_2]
    exact le_sup_right
  | succ i _ ih =>
    rw [subgroupElim_3]
    split_ifs
    · rw [submoduleSubfieldIdentity_2]
      exact le_sup_of_le_left ih
    · exact ih
end depInProof_151

end ContainsSpecialLinearNumberField
end Arithmetic.ConstantTuple

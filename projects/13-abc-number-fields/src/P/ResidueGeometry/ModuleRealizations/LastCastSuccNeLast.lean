import P.ResidueGeometry.ModuleRealizations.LamSubmoduleCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace PrimeNeZeroCondition_41

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ}

def lastInProof_3 {ρ : Type} (j : Fin n) (c : ρ → ℝ≥0) : ρ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j then c q.1 else 0

theorem smulApplySmulEqMulEq_5 {ρ : Type} (j : Fin n) (t : ℝ≥0) (c : ρ → ℝ≥0) : lastInProof_3 j (t • c) =
    t • lastInProof_3 j c := by
  funext q
  simp only [lastInProof_3, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem sumIdentity_295 {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (j : Fin n) (c d : ρ → ℝ≥0) :
    ∑ x, ∑ y, (lastInProof_3 j c x : ℝ) * Ultralimits.cardEqT ρ n κ x y * lastInProof_3 j d y =
      ((j : ℕ) + 1) * κ * ∑ r, (c r : ℝ) * d r := by
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single j (fun j' _ h => by simp [lastInProof_3, h]) (by simp), Fintype.sum_prod_type,
    Finset.sum_eq_single r (fun r' _ h => by simp [Ultralimits.cardEqT, Ne.symm h]) (by simp),
    Finset.sum_eq_single j (fun j' _ h => by simp [lastInProof_3, h]) (by simp)]
  simp [lastInProof_3, Ultralimits.cardEqT]
  ring

omit [Fact p.Prime] in
theorem zModToFunGt_6 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (V : B → MixedSampleSpace → ZMod (p ^ n))
    (hU : IsUniformLocal fun ω α => Sum.elim Z V α ω) : IsUniformLocal fun ω α => Z α ω := by
  let f : (A ⊕ B → ZMod (p ^ n)) →+ (A → ZMod (p ^ n)) :=
    { toFun := fun g a => g (Sum.inl a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact hU.comp (ResidueGeometry.cardEqFintypeCardCardSubtype f fun g => ⟨Sum.elim g 0, rfl⟩)

omit [NeZero p] in
theorem updateRowInProof {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (WittVectorSubfieldCarrier p)}
    {α γ : σ}
    (hαγ : α ≠ γ) (s : WittVectorSubfieldCarrier p) (hw : OrthonormalCondition w) : OrthonormalCondition (w.updateRow α (w α + s • w γ)) := by
  rw [OrthonormalCondition, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, ((w.updateRow α (w α + s • w γ)) x l).coeff 0 =
      (w x l).coeff 0 + if x = α then s.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    by_cases hx : x = α
    · subst hx
      simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [hx]
  have key := hw (g + Pi.single γ (g α * s.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx
    simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x

variable {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n} {κ : ℝ}

theorem matrixIdentityEqOne_2 (hξ : BaseSubmoduleZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hU : IsUniformLocal fun ω α => Z α ω)
    (hw : OrthonormalCondition w) :
    ξ Z w 0 = 0 := by
  simpa using hξ.smul Z w 0 0 hU hw

theorem spanEqSum_7 (hξ : BaseSubmoduleZModBotData ζ ξ κ) {A σ ι : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hU : IsUniformLocal fun ω α => Z α ω)
    (hw : OrthonormalCondition w)
    (s : Finset ι) (g : ι → σ × Fin n → ℝ≥0) :
    ResidueGeometry.boxSum s (fun x => ξ Z w (g x)) = ξ Z w (∑ x ∈ s, g x) := by
  have key : ∀ l : List ι, (l.map fun x => ξ Z w (g x)).foldr (· ⊞₂ ·) 0 = ξ Z w (l.map g).sum := by
    intro l
    induction l with
    | nil => exact (matrixIdentityEqOne_2 hξ Z w hU hw).symm
    | cons x l ih => rw [List.map_cons, List.foldr_cons, ih, List.map_cons, List.sum_cons,
                       hξ.add Z w _ _ hU hw]
  rw [ResidueGeometry.boxSum, key, Finset.sum_map_toList]

theorem singleEqMatrix_4 (hξ : BaseSubmoduleZModBotData ζ ξ κ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    [DecidableEq ρ]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (M : Matrix ρ A (WittVectorSubfieldCarrier p)) (hU : IsUniformLocal fun ω α => Z α ω)
    (hM : OrthonormalCondition M) (j : Fin n)
    (r : ρ) {v : A → WittVectorSubfieldCarrier p} (hvImpl : M r = v) :
    ξ Z M (lastInProof_3 j (Pi.single r 1)) = ξ Z (matrixInProof_289 v) (Pi.single ((), j) 1) := by
  rw [hξ.sub Z M ⟨fun _ : Unit => r, fun _ _ _ => rfl⟩ _ hU hM ?_]
  · subst hvImpl
    congr 1
    funext q
    obtain ⟨⟨⟩, j'⟩ := q
    show lastInProof_3 j (Pi.single r 1) (r, j') =
        (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) ((), j')
    simp [lastInProof_3, Pi.single_apply]
  · rintro ⟨r', j'⟩ hr
    have : r' ≠ r := fun h => hr ⟨(), h.symm⟩
    simp [lastInProof_3, this]

theorem elimIdentity_67 (hξ : BaseSubmoduleZModBotData ζ ξ κ) {A B σ : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B]
    [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (V : B → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (a : σ × Fin n → ℝ≥0) (hU : IsUniformLocal fun ω α => Sum.elim Z V α ω) (hw : OrthonormalCondition w) :
    ξ Z w a = ξ (Sum.elim Z V) (Matrix.of fun s => Sum.elim (w s) 0) a := by
  let P : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = Sum.inl α then 1 else 0
  have e : ∀ α ω, ∑ β, (P α β : ZMod (p ^ n)) * Sum.elim Z V β ω = Z α ω := fun α ω => by
    simp [P]
  have h := hξ.pull (Sum.elim Z V) P w a hU (by simp only [e]; exact zModToFunGt_6 Z V hU) hw
  simp only [e] at h
  rw [h]
  congr 1
  ext s β
  cases β <;> simp [P, Matrix.mul_apply]

theorem updateRowIdentity_4 (hξ : BaseSubmoduleZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (a : σ × Fin n → ℝ≥0) (α : σ)
    (χ : σ → WittVectorSubfieldCarrier p)
    (hU : IsUniformLocal fun ω α => Z α ω) (hw : OrthonormalCondition w)
    (hlev : ∀ γ m, subMembership (fun j => a (α, j)) m ≤ subMembership (fun j => a (γ, j)) m) (s : Finset σ)
    (hs : α ∉ s) :
    OrthonormalCondition (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero, Matrix.updateRow_eq_self]
    exact ⟨hw, rfl⟩
  | @insert γ s hγ ih =>
    have hNeInProof : α ≠ γ := fun h => hs (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨hf, he⟩ := ih fun h => hs (Finset.mem_insert_of_mem h)
    have eq : w.updateRow α (w α + ∑ x ∈ insert γ s, χ x • w x) =
        (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)).updateRow α
          ((w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) α +
            ((p : WittVectorSubfieldCarrier p) ^ 0 * χ γ) • (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) γ) := by
      ext r x
      by_cases hr : r = α
      · subst hr
        simp [Finset.sum_insert hγ, Matrix.updateRow_ne hNeInProof.symm, Finset.sum_apply]
        ring_nf
      · simp [Matrix.updateRow_ne hr]
    rw [eq]
    refine ⟨?_, (hξ.mvPolynomialDvdAeval Z _ a α γ 0 (χ γ) hNeInProof hU hf fun m => by simpa using hlev γ m).trans he⟩
    simpa using updateRowInProof hNeInProof (χ γ) hf

def elimInProof_123 {A N L : Type} [DecidableEq N] (i : N) : A ⊕ N × L → WittVectorSubfieldCarrier p :=
  Sum.elim 0 fun q => if q.1 = i then 1 else 0

def matrixEqCard {A N L : Type} [DecidableEq A] [DecidableEq N] [DecidableEq L] (k : L → A) (c : L → ℕ)
    (t : L → PrimeFieldClosure p)
    (i : N) (l : L) : A ⊕ N × L → WittVectorSubfieldCarrier p :=
  Sum.elim (Pi.single (k l) ((p : WittVectorSubfieldCarrier p) ^ c l * WittVector.teichmuller p (t l)))
      (Pi.single (i, l) 1)

section Frames

variable {A : Type} [DecidableEq A] {L : ℕ} (k : Fin (L + 1) → A) (c : Fin (L + 1) → ℕ)
  (t : Fin (L + 1) → PrimeFieldClosure p)

def matrixInProof_393 (N : ℕ) : Matrix (Option (Fin (N + 1) × Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1))
    (WittVectorSubfieldCarrier p) :=
  Matrix.of fun r => r.elim (Sum.elim (singleWittVector k c t) 0) fun q =>
    if q.2 = Fin.last L then elimInProof_123 q.1 else matrixEqCard k c t q.1 q.2

def comapEqValuation {N : ℕ} (i : Fin (N + 1)) (r : Option (Fin (L + 1))) :
    Option (Fin (N + 1) × Fin (L + 1)) :=
  r.elim (some (i, Fin.last L)) fun l => if l = Fin.last L then none else some (i, l)

omit [Fact p.Prime] [NeZero p] in
theorem injectiveInProof_115 {N : ℕ} (i : Fin (N + 1)) : Function.Injective (comapEqValuation (L := L) i) := by
  rintro (_ | l) (_ | l') h
  · rfl
  · simp only [comapEqValuation, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [comapEqValuation, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [comapEqValuation, Option.elim] at h
    split_ifs at h with h1 h2 <;> simp_all

def matrixInProof_517 {N : ℕ} (i : Fin (N + 1)) :
    Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun r => r.elim (elimInProof_123 i) fun l => if l =
      Fin.last L then Sum.elim (singleWittVector k c t) 0 else matrixEqCard k c t i l

def matrixInProof_546 {N : ℕ} (i : Fin (N + 1)) :
    Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun r => r.elim (elimInProof_123 i) (matrixEqCard k c t i)

def castNonnegCoefficientNorm (r : Option (Fin (L + 1))) : WittVectorSubfieldCarrier p :=
  r.elim 1 fun l => if l = Fin.last L then 0 else -1

omit [NeZero p] in
theorem matrixIdentity_593 {N : ℕ} (i : Fin (N + 1)) : matrixInProof_517 k c t i =
    (matrixInProof_393 k c t N).submatrix (comapEqValuation i) id := by
  ext r x : 2
  rcases r with _ | l
  · simp [matrixInProof_517, matrixInProof_393, comapEqValuation]
  · by_cases hl : l = Fin.last L <;> simp [matrixInProof_517, matrixInProof_393, comapEqValuation, hl]

omit [NeZero p] in
theorem matrixIdentity_843 {N : ℕ} (i : Fin (N + 1)) : matrixInProof_546 k c t i =
    (matrixInProof_517 k c t i).updateRow (some (Fin.last L))
    (matrixInProof_517 k c t i (some (Fin.last L)) +
      ∑ γ ∈ Finset.univ.erase (some (Fin.last L)),
          (castNonnegCoefficientNorm γ : WittVectorSubfieldCarrier p) • matrixInProof_517 k c t i γ) := by
  rw [Finset.sum_erase _ (by simp [castNonnegCoefficientNorm])]
  have hNeInProof : ∀ m : Fin L, Fin.last L ≠ m.castSucc := fun m => (Fin.castSucc_ne_last m).symm
  ext r x : 2
  rcases r with _ | l
  · simp [matrixInProof_546, matrixInProof_517, Matrix.updateRow_apply]
  · by_cases hl : l = Fin.last L
    · subst hl
      rcases x with a | ⟨i', l'⟩
      · simp [matrixInProof_546, matrixInProof_517, castNonnegCoefficientNorm, matrixEqCard, elimInProof_123, singleWittVector, Fintype.sum_option,
            Finset.sum_apply,
          Fin.sum_univ_castSucc]
      · simp [matrixInProof_546, matrixInProof_517, castNonnegCoefficientNorm, matrixEqCard, elimInProof_123, Fintype.sum_option, Finset.sum_apply,
          Fin.sum_univ_castSucc, Pi.single_apply]
        by_cases hi : i' = i
        · subst hi
          induction l' using Fin.lastCases with
          | last => simp [hNeInProof]
          | cast m => simp [Fin.castSucc_inj, Finset.filter_eq, Fin.castSucc_ne_last]
        · simp [hi]
    · simp [matrixInProof_546, matrixInProof_517, hl, Matrix.updateRow_apply]

omit [NeZero p] in
theorem matrixInProof_352 (N : ℕ) (hw : OrthonormalCondition (matrixInProof_289 (singleWittVector k c t))) :
    OrthonormalCondition (matrixInProof_393 k c t N) := by
  have hw0 := LinearIndependent.ne_zero () hw
  unfold OrthonormalCondition
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ x, ∑ r, g r * (matrixInProof_393 k c t N r x).coeff 0 = 0 := fun x => by
    simpa [Finset.sum_apply] using congrFun hg x
  have hsetImpl : ∀ i, g (some (i, Fin.last L)) = 0 := fun i => by
    have := ev (Sum.inr (i, Fin.last L))
    rw [Fintype.sum_eq_single (some (i, Fin.last L))] at this
    · simpa [matrixInProof_393, elimInProof_123] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [matrixInProof_393]
      · by_cases hl : l' = Fin.last L
        · subst hl
          have hi : i' ≠ i := fun h => hr (h ▸ rfl)
          simp [matrixInProof_393, elimInProof_123, Ne.symm hi]
        · simp [matrixInProof_393, matrixEqCard, hl]
  have coreInProof_95 : ∀ i (m : Fin L), g (some (i, m.castSucc)) = 0 := fun i m => by
    have := ev (Sum.inr (i, m.castSucc))
    rw [Fintype.sum_eq_single (some (i, m.castSucc))] at this
    · simpa [matrixInProof_393, matrixEqCard, Fin.castSucc_ne_last] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [matrixInProof_393]
      · by_cases hl : l' = Fin.last L
        · subst hl
          by_cases hi : i' = i
          · subst hi
            simp [hsetImpl]
          · simp [matrixInProof_393, elimInProof_123, Ne.symm hi]
        · have hq : (i, m.castSucc) ≠ (i', l') := fun h => hr (h ▸ rfl)
          simp [matrixInProof_393, matrixEqCard, hl, Pi.single_eq_of_ne hq]
  have hsome : ∀ q, g (some q) = 0 := by
    rintro ⟨i, l⟩
    induction l using Fin.lastCases with
    | last => exact hsetImpl i
    | cast m => exact coreInProof_95 i m
  have hnone : g none = 0 := by
    by_contra h
    refine hw0 (funext fun a => ?_)
    have := ev (Sum.inl a)
    simpa [Fintype.sum_option, hsome, matrixInProof_393, matrixInProof_289, h] using this
  rintro (_ | q)
  · exact hnone
  · exact hsome q

def elimInProof_118 (N : ℕ) (i : Fin (N + 1)) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 :=
  fun r => r.elim 1 fun q => if q.1 = i then 1 else 0

def elimInProof_105 (N : ℕ) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 :=
  fun r => r.elim 1 fun _ => ((N + 1 : ℕ) : ℝ≥0)⁻¹

omit [Fact p.Prime] [NeZero p] in
theorem sumGeElim (N : ℕ) (j : Fin n) :
    ∑ i, lastInProof_3 j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • elimInProof_118 (L := L) N i) = lastInProof_3 j (elimInProof_105 N) := by
  funext ⟨r, j'⟩
  simp only [lastInProof_3, Finset.sum_apply]
  by_cases h : j' = j
  · rcases r with _ | ⟨i', l⟩
    · simp [h, elimInProof_118, elimInProof_105]
    · simp [h, elimInProof_118, elimInProof_105]
  · simp [h]

variable {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n} {κ : ℝ}

theorem elimMatrixEqElim (hξ : BaseSubmoduleZModBotData ζ ξ κ) [Fintype A] (Z : A → MixedSampleSpace → ZMod (p ^ n)) {N : ℕ}
    (V : Fin (N + 1) × Fin (L + 1) → MixedSampleSpace → ZMod (p ^ n)) (j : Fin n)
    (hU : IsUniformLocal fun ω α => Sum.elim Z V α ω)
    (hw : OrthonormalCondition (matrixInProof_289 (singleWittVector k c t))) (i : Fin (N + 1)) :
    elimMatrix_3 ξ Z V k c t j i = ξ (Sum.elim Z V) (matrixInProof_393 k c t N) (lastInProof_3 j (elimInProof_118 N i)) := by
  have hB := matrixInProof_352 k c t N hw
  have hF : OrthonormalCondition (matrixInProof_517 k c t i) := by
    rw [matrixIdentity_593]
    exact hB.comp _ (injectiveInProof_115 i)
  obtain ⟨hG, logSc⟩ := updateRowIdentity_4 hξ (Sum.elim Z V) (matrixInProof_517 k c t i) (lastInProof_3 j 1)
      (some (Fin.last L)) castNonnegCoefficientNorm
    hU hF (fun _ _ => by simp [lastInProof_3]) (Finset.univ.erase (some (Fin.last L)))
        (Finset.notMem_erase _ _)
  rw [← matrixIdentity_843] at hG logSc
  have mulLeAdd : (fun l => ξ (Sum.elim Z V) (matrixInProof_289 (matrixEqCard k c t i l)) (Pi.single ((), j) 1)) =
      fun l => ξ (Sum.elim Z V) (matrixInProof_546 k c t i) (lastInProof_3 j (Pi.single (some l) 1)) :=
    funext fun l => (singleEqMatrix_4 hξ _ _ hU hG j (some l) (v := matrixEqCard k c t i l) rfl).symm
  change ξ (Sum.elim Z V) (matrixInProof_289 (elimInProof_123 i)) (Pi.single ((), j) 1) ⊞₂
    ResidueGeometry.boxSum Finset.univ (fun l =>
        ξ (Sum.elim Z V) (matrixInProof_289 (matrixEqCard k c t i l)) (Pi.single ((), j) 1)) = _
  rw [mulLeAdd, ← singleEqMatrix_4 hξ _ _ hU hG j none (v := elimInProof_123 i) rfl, spanEqSum_7 hξ _ _ hU hG,
      ← hξ.add _ _ _ _ hU hG]
  have hsum : lastInProof_3 j (Pi.single none 1) + ∑ l, lastInProof_3 j (Pi.single (some l) 1) =
      lastInProof_3 j (1 : Option (Fin (L + 1)) → ℝ≥0) := by
    funext ⟨r, j'⟩
    simp only [lastInProof_3, Pi.add_apply, Finset.sum_apply]
    by_cases h : j' = j
    · rcases r with _ | l <;> simp [h, Pi.single_apply]
    · simp [h]
  rw [hsum, logSc, hξ.sub _ (matrixInProof_393 k c t N) ⟨comapEqValuation i, injectiveInProof_115 i⟩ _ hU hB ?_]
  · congr 1
    · exact matrixIdentity_593 k c t i
    funext ⟨r, j'⟩
    show lastInProof_3 j 1 (r, j') = lastInProof_3 j (elimInProof_118 N i) (comapEqValuation i r, j')
    by_cases h : j' = j
    · rcases r with _ | l
      · simp [lastInProof_3, elimInProof_118, comapEqValuation, h]
      · by_cases hl : l = Fin.last L <;> simp [lastInProof_3, elimInProof_118, comapEqValuation, h, hl]
    · simp [lastInProof_3, h]
  · rintro ⟨r, j'⟩ hr
    rcases r with _ | ⟨i', l⟩
    · exact absurd ⟨some (Fin.last L), by simp [comapEqValuation]⟩ hr
    · by_cases hi : i' = i
      · subst hi
        by_cases hl : l = Fin.last L
        · exact absurd ⟨none, by simp [comapEqValuation, hl]⟩ hr
        · exact absurd ⟨some l, by simp [comapEqValuation, hl]⟩ hr
      · simp [lastInProof_3, elimInProof_118, hi]

end Frames

end PrimeNeZeroCondition_41

open PrimeNeZeroCondition_41 in
theorem absurdMatrix : PrimeNeZeroCondition_41 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z N L V k c t j hU hw
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := by
    rcases L with _ | L
    · exact absurd (funext fun a => by simp [matrixInProof_289, singleWittVector]) (LinearIndependent.ne_zero () hw)
    · exact ⟨L, rfl⟩
  have hB := matrixInProof_352 k c t N hw
  have hfunImpl : (fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • elimMatrix_3 ξ Z V k c t j i) =
      fun i => ξ (Sum.elim Z V) (matrixInProof_393 k c t N) (lastInProof_3 j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • elimInProof_118 N i)) :=
    funext fun i => by rw [elimMatrixEqElim k c t hξ Z V j hU hw i, smulApplySmulEqMulEq_5, hξ.smul _ _ _ _ hU hB]
  rw [hfunImpl, spanEqSum_7 hξ _ _ hU hB, sumGeElim,
    (elimIdentity_67 hξ Z V _ _ hU hw).trans (singleEqMatrix_4 hξ _ _ hU hB j none
        (v := Sum.elim (singleWittVector k c t) 0) rfl).symm,
    integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, hξ.gram _ _ _ _ hU hB, hξ.gram _ _ _ _ hU hB,
        hξ.gram _ _ _ _ hU hB,
    sumIdentity_295, sumIdentity_295, sumIdentity_295]
  apply le_of_eq
  simp [Fintype.sum_option, elimInProof_105, Pi.single_apply]
  field_simp
  ring

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition5

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime]

private theorem unfoldLinearIndependentIff {A σ : Type} [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (f : σ → A)
    (α₀ : σ) (hd : ∀ α, (w α (f α)).coeff 0 ≠ 0)
    (ho : ∀ α, α ≠ α₀ → ∀ β, β ≠ α → (w α (f β)).coeff 0 = 0) : OrthonormalCondition w := by
  unfold OrthonormalCondition
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ β, ∑ α, g α * (w α (f β)).coeff 0 = 0 := fun β => by
    simpa [Finset.sum_apply] using congrFun hg (f β)
  have h0 : g α₀ = 0 := by
    have := ev α₀
    rw [Finset.sum_eq_single α₀ (fun α _ hα => by rw [ho α hα α₀ (Ne.symm hα), mul_zero])
        (by simp)] at this
    exact (mul_eq_zero.1 this).resolve_right (hd α₀)
  intro β
  by_cases hβ : β = α₀
  · exact hβ ▸ h0
  have := ev β
  rw [Finset.sum_eq_single β (fun α _ hα => by
      by_cases h : α = α₀
      · rw [h, h0, zero_mul]
      · rw [ho α h β (Ne.symm hα), mul_zero]) (by simp)] at this
  exact (mul_eq_zero.1 this).resolve_right (hd β)

private theorem matrixGt_28 {A : Type} (v : A → WittVectorSubfieldCarrier p) (a : A) (ha : (v a).coeff 0 ≠ 0) :
    OrthonormalCondition (Matrix.of fun (_ : Unit) => v) :=
  unfoldLinearIndependentIff _ (fun _ => a) () (fun _ => ha) (fun _ h => absurd rfl h)

private theorem zDivisibility (x : WittVectorSubfieldCarrier p) (h : x.coeff 0 = 0) : (p : WittVectorSubfieldCarrier p) ∣ x := by
  by_cases hx : x = 0
  · exact hx ▸ dvd_zero _
  obtain ⟨k, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
  cases k with
  | zero => simp at h; exact absurd h hb
  | succ k => exact ⟨(p : WittVectorSubfieldCarrier p) ^ k * b, by ring⟩

private theorem expBound_5 (n : ℕ) (x : WittVectorSubfieldCarrier p) : ∃ t : ℕ → PrimeFieldClosure p,
    (p : WittVectorSubfieldCarrier p) ^ n ∣ x - ∑ c ∈ Finset.range n,
        (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t c) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t, y, hy⟩ := ih
    obtain ⟨z, hz⟩ := zDivisibility (y - WittVector.teichmuller p (y.coeff 0)) (by
      have := (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p)).map_sub y
          (WittVector.teichmuller p (y.coeff 0))
      simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
          sub_self] at this
      exact this)
    refine ⟨fun c => if c < n then t c else y.coeff 0, z, ?_⟩
    have e : ∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p
        (if c < n then t c else y.coeff 0) =
        ∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t c) :=
      Finset.sum_congr rfl fun c hc => by rw [ite_eq_left (Finset.mem_range.1 hc)]
    simp only [Finset.sum_range_succ, e, lt_irrefl, ite_false]
    calc x - (∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t c) +
          (p : WittVectorSubfieldCarrier p) ^ n * WittVector.teichmuller p (y.coeff 0))
        = (p : WittVectorSubfieldCarrier p) ^ n * (y - WittVector.teichmuller p (y.coeff 0)) := by
          rw [← sub_sub, hy]; ring
      _ = (p : WittVectorSubfieldCarrier p) ^ (n + 1) * z := by rw [hz]; ring

section TruncCarrier
variable {A J : Type} [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ}

private def arithmeticAllDegreesForm_48 (a : A) (k : J → A) (s : J → WittVectorSubfieldCarrier p) (l : A) : WittVectorSubfieldCarrier p :=
  (if l = a then 1 else 0) + ∑ j, if k j = l then s j else 0

private def matrixInProof_184 (k : J → A) (s : J → WittVectorSubfieldCarrier p) (b : Fin N × J) : A ⊕ (Fin N × J) → WittVectorSubfieldCarrier p :=
  Sum.elim (fun l => if k b.2 = l then s b.2 else 0) fun b' => if b' = b then 1 else 0

private def matrixInProof_393 (a : A) (k : J → A) (s : J → WittVectorSubfieldCarrier p) :
    Matrix (Option (Fin N × J)) (A ⊕ (Fin N × J)) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun α => α.elim (Sum.elim (arithmeticAllDegreesForm_48 a k s) 0) (matrixInProof_184 k s)

private def matrixInProof_677 (a : A) (k : J → A) (s : J → WittVectorSubfieldCarrier p) (i : Fin N) (t : Finset J) :
    Matrix (Option J) (A ⊕ (Fin N × J)) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun α => α.elim (Sum.elim (arithmeticAllDegreesForm_48 a k s) 0 - ∑ j ∈ t, matrixInProof_184 k s (i, j)) fun j =>
      matrixInProof_184 k s (i, j)

private def matrixInProof_420 (a : A) (i : Fin N) : A ⊕ (Fin N × J) → ℤ :=
  Sum.elim (fun l => if l = a then 1 else 0) fun b => if b.1 = i then -1 else 0

variable {a : A} {k : J → A} {s : J → WittVectorSubfieldCarrier p}

omit [Fintype J] in
private theorem matrixEqZero_79 (hka : ∀ j, k j = a → s j = 0) (b : Fin N × J) :
    (matrixInProof_184 k s b (.inl a)).coeff 0 = 0 := by
  by_cases h : k b.2 = a
  · simp [matrixInProof_184, h, hka _ h]
  · simp [matrixInProof_184, h]

omit [DecidableEq J] in
private theorem oneIdentity_161 (hka : ∀ j, k j = a → s j = 0) : arithmeticAllDegreesForm_48 a k s a = 1 := by
  simp only [arithmeticAllDegreesForm_48, ite_true]
  rw [Finset.sum_eq_zero fun j _ => by by_cases h : k j = a <;> simp [h, hka], add_zero]

private theorem matrixInProof_352 (hka : ∀ j, k j = a → s j = 0) :
    OrthonormalCondition (matrixInProof_393 (N := N) a k s) := by
  refine unfoldLinearIndependentIff _ (fun α => α.elim (.inl a) .inr) none
      (fun α => ?_) fun α hα β hβ => ?_
  · cases α with
    | none => simp [matrixInProof_393, oneIdentity_161 hka]
    | some b => simp [matrixInProof_393, matrixInProof_184]
  · cases α with
    | none => exact absurd rfl hα
    | some b =>
      cases β with
      | none => simpa [matrixInProof_393] using matrixEqZero_79 hka b
      | some b' =>
        have hb : b' ≠ b := fun h => hβ (congrArg some h)
        simp [matrixInProof_393, matrixInProof_184, hb]

private theorem matrixInProof_561 (hka : ∀ j, k j = a → s j = 0) (i : Fin N) (t : Finset J) :
    OrthonormalCondition (matrixInProof_677 a k s i t) := by
  refine unfoldLinearIndependentIff _ (fun α => α.elim (.inl a) fun j => .inr (i, j)) none (fun α => ?_)
    fun α hα β hβ => ?_
  · cases α with
    | none =>
      have : ∑ j ∈ t, matrixInProof_184 k s (i, j) (.inl a) = 0 := Finset.sum_eq_zero fun j _ => by
        by_cases h : k j = a
        · simp [matrixInProof_184, h, hka _ h]
        · simp [matrixInProof_184, h]
      simp [matrixInProof_677, oneIdentity_161 hka, Finset.sum_apply, this]
    | some j => simp [matrixInProof_677, matrixInProof_184]
  · cases α with
    | none => exact absurd rfl hα
    | some j =>
      cases β with
      | none => simpa [matrixInProof_677] using matrixEqZero_79 hka (i, j)
      | some j' =>
        have hj : j' ≠ j := fun h => hβ (congrArg some h)
        simp [matrixInProof_677, matrixInProof_184, hj]

private theorem matrixIdentity_841 (i : Fin N) {t : Finset J} {j : J} (hj : j ∉ t) :
    (matrixInProof_677 a k s i t).updateRow none
        (matrixInProof_677 a k s i t none + ((p : WittVectorSubfieldCarrier p) ^ 0 * -1) • matrixInProof_677 a k s i t (some j)) =
      matrixInProof_677 a k s i (insert j t) := by
  refine Matrix.ext fun α β => ?_
  cases α with
  | none =>
    simp only [Matrix.updateRow_self, matrixInProof_677, Matrix.of_apply, Option.elim, Finset.sum_insert hj,
        Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, pow_zero, one_mul, smul_eq_mul]
    ring
  | some j' => simp [matrixInProof_677, Matrix.updateRow_ne]

private theorem matrixIdentity_786 (i : Fin N) :
    matrixInProof_677 a k s i Finset.univ none = fun β => ((matrixInProof_420 (J := J) a i β : ℤ) : WittVectorSubfieldCarrier p) := by
  funext β
  cases β with
  | inl l =>
    simp only [matrixInProof_677, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inl,
        Finset.sum_apply, matrixInProof_184,
      arithmeticAllDegreesForm_48, matrixInProof_420]
    split_ifs <;> simp
  | inr b =>
    simp only [matrixInProof_677, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inr,
        Finset.sum_apply, matrixInProof_184,
      matrixInProof_420, Pi.zero_apply, zero_sub]
    by_cases h : b.1 = i
    · rw [ite_eq_left h, Finset.sum_eq_single b.2
          (fun j _ hj => ite_eq_right fun e => hj (by rw [e])) (by simp)]
      simp [Prod.ext_iff, h]
    · rw [ite_eq_right h, Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h (by rw [e])]
      simp
end TruncCarrier

section Rule
variable [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n} {ρ : SubmoduleZModCarrier W n} {κ : ℝ}

private def arithmeticAllDegreesForm_59 {σ : Type} (j₀ : Fin n) (e : σ → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j₀ then e q.1 else 0

private theorem sumIdentity_277 {σ ι : Type} (j₀ : Fin n) (e : ι → σ → ℝ≥0) (t : Finset ι) :
    arithmeticAllDegreesForm_59 j₀ (∑ i ∈ t, e i) = ∑ i ∈ t, arithmeticAllDegreesForm_59 j₀ (e i) := by
  funext q
  simp only [arithmeticAllDegreesForm_59, Finset.sum_apply]
  split_ifs <;> simp

private theorem smulApplyEq {σ : Type} (j₀ : Fin n) (c : ℝ≥0) (e : σ → ℝ≥0) :
    arithmeticAllDegreesForm_59 j₀ (c • e) = c • arithmeticAllDegreesForm_59 j₀ e := by
  funext q
  simp only [arithmeticAllDegreesForm_59, Pi.smul_apply]
  split_ifs <;> simp

private theorem singleIdentity_81 {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n) :
    arithmeticAllDegreesForm_59 j₀ (fun _ : σ => (1 : ℝ≥0)) = ∑ α, arithmeticAllDegreesForm_59 j₀ (Pi.single α 1) := by
  rw [← sumIdentity_277]
  congr 1
  funext β
  simp [Finset.sum_apply, Pi.single_apply]

private theorem sumIdentity_247 {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n)
    (e e' : σ → ℝ≥0) :
    ∑ x, ∑ y, (arithmeticAllDegreesForm_59 j₀ e x : ℝ) * Ultralimits.cardEqT σ n κ x y * (arithmeticAllDegreesForm_59 j₀ e' y : ℝ) =
      ((j₀ : ℕ) + 1) * κ * ∑ α, (e α : ℝ) * e' α := by
  simp only [arithmeticAllDegreesForm_59, Ultralimits.cardEqT, Fintype.sum_prod_type]
  simp [apply_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

private theorem valueEqZero_708 (hρ : BaseSubmoduleZModBotData ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    (E : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hE : IsUniformLocal fun ω α => E α ω)
    (hw : OrthonormalCondition w) :
    ρ E w 0 = 0 := by
  simpa [RadialMetricAction.zero_smul'] using hρ.smul E w 0 0 hE hw

omit [NeZero p] in
private theorem sumIdentity_404 {X X' ι : Type} (Φ : (X → ℝ≥0) → W.M.F) (Φ' : (X' → ℝ≥0) → W.M.F)
    (add : ∀ a b, Φ (a + b) = Φ a ⊞₂ Φ b) (add' : ∀ a b, Φ' (a + b) = Φ' a ⊞₂ Φ' b)
    (zero : Φ 0 = Φ' 0)
    (c : ι → X → ℝ≥0) (c' : ι → X' → ℝ≥0) (hc : ∀ i, Φ (c i) = Φ' (c' i)) (t : Finset ι) :
    Φ (∑ i ∈ t, c i) = Φ' (∑ i ∈ t, c' i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add, add', hc, ih]

private theorem singleEqMatrix_3 (hρ : BaseSubmoduleZModBotData ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ] [DecidableEq σ]
    (E : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hE : IsUniformLocal fun ω α => E α ω)
    (hw : OrthonormalCondition w) (α : σ)
    (j₀ : Fin n) :
    ρ E w (arithmeticAllDegreesForm_59 j₀ (Pi.single α 1)) =
        ρ E (Matrix.of fun _ : Unit => w α) (Pi.single ((), j₀) 1) := by
  let i : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have hi : ∀ u, i u = α := fun _ => rfl
  rw [hρ.sub E w i _ hE hw fun q hq => ?_]
  · congr 1
    funext q
    simp [arithmeticAllDegreesForm_59, Pi.single_apply, Prod.ext_iff, hi]
  · have : q.1 ≠ α := fun h => hq ⟨(), h.symm⟩
    simp [arithmeticAllDegreesForm_59, this]

private theorem distEqSum_3 (hρ : BaseSubmoduleZModBotData ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    [DecidableEq σ] (E : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p))
        (hE : IsUniformLocal fun ω α => E α ω)
    (hw : OrthonormalCondition w) (j₀ : Fin n) (e e' : σ → ℝ≥0) :
    dist (ρ E w (arithmeticAllDegreesForm_59 j₀ e)) (ρ E w (arithmeticAllDegreesForm_59 j₀ e')) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * ∑ α, ((e α : ℝ) - e' α) ^ 2 := by
  rw [distEqMatrix, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw,
      sumIdentity_247,
    sumIdentity_247, sumIdentity_247]
  have e : ∑ α, ((e α : ℝ) - e' α) ^ 2 = ∑ α, (e α : ℝ) * e α + ∑ α, (e' α : ℝ) * e' α -
      2 * ∑ α, (e α : ℝ) * e' α := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

private theorem matrixIdentity_546 (hρ : BaseSubmoduleZModBotData ζ ρ κ) {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B]
    [DecidableEq B] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (E : A ⊕ B → MixedSampleSpace → ZMod (p ^ n))
        (hEZ : ∀ l, E (.inl l) = Z l)
    (hZImpl : IsUniformLocal fun ω α => Z α ω) (hE : IsUniformLocal fun ω α => E α ω) (v : A → WittVectorSubfieldCarrier p)
    (hvImpl : OrthonormalCondition (Matrix.of fun _ : Unit => v)) (q : Unit × Fin n → ℝ≥0) :
    ρ Z (Matrix.of fun _ : Unit => v) q = ρ E (Matrix.of fun _ : Unit => Sum.elim v 0) q := by
  let L : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = .inl α then 1 else 0
  have evalEqZero_3 : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * E β ω = Z α ω := fun α ω => by
    simp [L, hEZ]
  have hZ' : IsUniformLocal fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * E β ω := by simpa only [evalEqZero_3] using hZImpl
  have h := hρ.pull E L (Matrix.of fun _ : Unit => v) q hE hZ' hvImpl
  simp only [evalEqZero_3] at h
  rw [h]
  congr 1
  funext u β
  cases β with
  | inl l => simp [L, Matrix.mul_apply]
  | inr b => simp [L, Matrix.mul_apply]

private theorem zModIdentity_147 (hρ : BaseSubmoduleZModBotData ζ ρ κ) {A : Type} [Fintype A] [DecidableEq A]
    (E : A → MixedSampleSpace → ZMod (p ^ n)) (hE : IsUniformLocal fun ω α => E α ω) (L : A → ℤ) (a : A) (ha : L a = 1)
    (q : Unit × Fin n → ℝ≥0) :
    (IsUniformLocal fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω) ∧
      ρ E (Matrix.of fun _ : Unit => fun β => ((L β : ℤ) : WittVectorSubfieldCarrier p)) q =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * E β ω) q := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    AddMonoidHom.mk' (fun v _ => ∑ β, (L β : ZMod (p ^ n)) * v β) fun v v' => by
      funext _
      simp [mul_add, Finset.sum_add_distrib]
  have hu : IsUniformLocal fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω :=
    hE.comp (ResidueGeometry.cardEqFintypeCardCardSubtype f fun c => ⟨Pi.single a (c ()), funext fun _ => by
      simp [f, Pi.single_apply, ha]⟩)
  refine ⟨hu, ?_⟩
  have one : OrthonormalCondition (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) :=
    unfoldLinearIndependentIff _ id () (fun _ => by simp) fun _ h => absurd rfl h
  have h := hρ.pull E (Matrix.of fun (_ : Unit) β => L β)
      (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) q hE hu one
  simp only [Matrix.one_mul, Matrix.of_apply] at h
  rw [← hρ.base _ q hu, h]
  rfl
end Rule

section CastMatrixCondition
variable [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n} {ρ : SubmoduleZModCarrier W n} {κ : ℝ}
  {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ} {a : A} {k : J → A}
  {s : J → WittVectorSubfieldCarrier p}

private def elimInProof_52 (i : Fin N) : Option (Fin N × J) → ℝ≥0 :=
  fun α => α.elim 1 fun b => if b.1 = i then 1 else 0

private def elimInProof_120 (N : ℕ) : Option (Fin N × J) → ℝ≥0 := fun α => α.elim 1 fun _ => (N : ℝ≥0)⁻¹

private theorem matrixIdentity_776 (hρ : BaseSubmoduleZModBotData ζ ρ κ) (E : A ⊕ (Fin N × J) → MixedSampleSpace → ZMod (p ^ n))
    (hE : IsUniformLocal fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N)
    (t : Finset J) :
    ρ E (matrixInProof_677 a k s i t) (arithmeticAllDegreesForm_59 j₀ fun _ => 1) =
        ρ E (matrixInProof_677 a k s i ∅) (arithmeticAllDegreesForm_59 j₀ fun _ => 1) := by
  induction t using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih =>
    rw [← ih, ← matrixIdentity_841 i hj]
    exact hρ.mvPolynomialDvdAeval E _ _ none (some j) 0 (-1) (by simp) hE
        (matrixInProof_561 hka i t) fun _ => le_rfl

private theorem matrixIdentity_592 (hρ : BaseSubmoduleZModBotData ζ ρ κ) (E : A ⊕ (Fin N × J) → MixedSampleSpace → ZMod (p ^ n))
    (hE : IsUniformLocal fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N) :
    ρ E (matrixInProof_393 a k s) (arithmeticAllDegreesForm_59 j₀ (elimInProof_52 i)) =
      ρ E (matrixInProof_677 a k s i Finset.univ) (arithmeticAllDegreesForm_59 j₀ fun _ => 1) := by
  rw [matrixIdentity_776 hρ E hE hka j₀ i]
  let e : Option J ↪ Option (Fin N × J) :=
    ⟨Option.map fun j => (i, j), Option.map_injective fun _ _ h => (Prod.ext_iff.1 h).2⟩
  have he : ∀ α, e α = Option.map (fun j => (i, j)) α := fun _ => rfl
  rw [hρ.sub E _ e _ hE (matrixInProof_352 hka) fun q hq => ?_]
  · congr 1
    · funext α β
      cases α <;> simp [he, matrixInProof_393, matrixInProof_677]
    · funext q
      rcases q with ⟨α, j⟩
      cases α <;> simp [he, arithmeticAllDegreesForm_59, elimInProof_52]
  · rcases q with ⟨α, j⟩
    cases α with
    | none => exact absurd ⟨none, rfl⟩ hq
    | some b =>
      have : b.1 ≠ i := fun h => hq ⟨some b.2, by simp [he, ← h]⟩
      simp [arithmeticAllDegreesForm_59, elimInProof_52, this]

private theorem mulIdentity_2 (hρ : BaseSubmoduleZModBotData ζ ρ κ) (E : A ⊕ (Fin (N + 1) × J) → MixedSampleSpace → ZMod (p ^ n))
    (hE : IsUniformLocal fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    ρ E (matrixInProof_393 a k s) (arithmeticAllDegreesForm_59 j₀ (elimInProof_120 (N + 1))) =
      ((N : ℝ≥0) + 1)⁻¹ • ρ E (matrixInProof_393 a k s) (∑ i, arithmeticAllDegreesForm_59 j₀ (elimInProof_52 i)) := by
  rw [← hρ.smul _ _ _ _ hE (matrixInProof_352 hka), ← sumIdentity_277, ← smulApplyEq]
  congr 2
  funext α
  cases α with
  | none =>
    simp only [elimInProof_120, elimInProof_52, Option.elim, Pi.smul_apply, Finset.sum_apply,
        Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [inv_mul_cancel₀ (by positivity)]
  | some b =>
    simp [elimInProof_120, elimInProof_52, Finset.sum_apply]

private theorem distEqCard_2 (hρ : BaseSubmoduleZModBotData ζ ρ κ) (Z : A → MixedSampleSpace → ZMod (p ^ n))
    (E : A ⊕ (Fin (N + 1) × J) → MixedSampleSpace → ZMod (p ^ n)) (hEZ : ∀ l, E (.inl l) = Z l)
    (hZImpl : IsUniformLocal fun ω α => Z α ω)
    (hE : IsUniformLocal fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    dist (ρ Z (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s) (Pi.single ((), j₀) 1))
        (ρ E (matrixInProof_393 a k s) (arithmeticAllDegreesForm_59 j₀ (elimInProof_120 (N + 1)))) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * (Fintype.card J / (N + 1)) := by
  have hvImpl : OrthonormalCondition (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s) :=
      matrixGt_28 _ a (by simp [oneIdentity_161 hka])
  rw [matrixIdentity_546 hρ Z E hEZ hZImpl hE _ hvImpl,
    show (Matrix.of fun _ : Unit => Sum.elim (arithmeticAllDegreesForm_48 a k s) (0 : Fin (N + 1) × J → WittVectorSubfieldCarrier p)) =
      Matrix.of fun _ : Unit => matrixInProof_393 a k s none from rfl,
    ← singleEqMatrix_3 hρ E _ hE (matrixInProof_352 hka) none j₀,
        distEqSum_3 hρ E _ hE (matrixInProof_352 hka)]
  congr 1
  rw [Fintype.sum_option]
  simp [elimInProof_120]
  field_simp
end CastMatrixCondition

theorem lamHZ_3 : LamGamCondition_4 := by
  intro p _ _ W _ D S U lam m hU hI ok coreInProof_95 o ho ξ finiteIndexInProof hξ hAevalIffEval A _ _ Z w hZImpl hw _
  have hZ' : IsUniformLocal fun ω α => ResidueGeometry.lowDigits p (o + 1) (Z α ω) := polynomialIdentityGt hZImpl fun _ => by omega
  obtain ⟨a, ha⟩ : ∃ a, (w () a).coeff 0 ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact (show LinearIndependent _ _ from hw).ne_zero () (funext h)
  obtain ⟨u, hu⟩ := WittVector.isUnit_of_coeff_zero_ne_zero _ ha
  let w₀ : A → WittVectorSubfieldCarrier p := fun l => ((u⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p) * w () l
  have hw₀ : w₀ a = 1 := by simp [w₀, ← hu]
  have hMatrixIdentity_94 : OrthonormalCondition (Matrix.of fun (α : Unit) l => ((u⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p) * w α l) :=
    matrixGt_28 w₀ a (by rw [hw₀]; simp)
  choose t ht using fun l => expBound_5 (m + 1) (w₀ l)
  let t' : A → ℕ → PrimeFieldClosure p := fun l c => if l = a then 0 else t l c
  let k : A × Fin (m + 1) → A := Prod.fst
  let s : A × Fin (m + 1) → WittVectorSubfieldCarrier p := fun j =>
      (p : WittVectorSubfieldCarrier p) ^ (j.2 : ℕ) * WittVector.teichmuller p (t' j.1 j.2)
  have hka : ∀ j, k j = a → s j = 0 := fun j h => by simp [k, s, t', h]
  have idealIdentity_2 : ∀ l, (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ w₀ l - arithmeticAllDegreesForm_48 a k s l := fun l => by
    by_cases hl : l = a
    · rw [hl, hw₀, oneIdentity_161 hka, sub_self]
      exact dvd_zero _
    · have e : arithmeticAllDegreesForm_48 a k s l = ∑ c ∈ Finset.range (m + 1),
          (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t l c) := by
        rw [← Fin.sum_univ_eq_sum_range (fun c =>
            (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t l c))]
        simp [arithmeticAllDegreesForm_48, hl, k, s, t', Fintype.sum_prod_type]
      rw [e]
      exact ht l
  have hZModIdentity_2 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ Z (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s) (Pi.single ((), ⟨o, ho⟩) 1) := by
    exact (hξ.2.unit Z w _ (fun _ => ((u⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p)) hZImpl hw fun _ =>
        Units.isUnit _).symm.trans
      (hξ.1.1.congr Z _ _ _ hZImpl hMatrixIdentity_94 fun _ l => idealIdentity_2 l)
  have hZModIdentity : finiteIndexInProof (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      finiteIndexInProof (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
        (Pi.single ((), Fin.last o) 1) := by
    exact (hAevalIffEval.2.unit _ w _ (fun _ => ((u⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p)) hZ' hw fun _ =>
        Units.isUnit _).symm.trans
      (hAevalIffEval.1.1.congr _ _ _ _ hZ' hMatrixIdentity_94 fun _ l => (pow_dvd_pow _ (by omega)).trans (idealIdentity_2 l))
  rw [hZModIdentity_2, hZModIdentity]

  have key : ∀ N : ℕ, dist (finiteIndexInProof (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 ≤
      4 * (((o : ℝ) + 1) * weightInner p (gam U) (gam U) * (Fintype.card (A × Fin (m + 1)) / (N + 1))) :=
          fun N => by
    obtain ⟨V, hY, -, -⟩ := hξ.1.1.indepFunGt (B := Fin (N + 1) × (A × Fin (m + 1))) Z Z hZImpl hZImpl
    have hY' : IsUniformLocal fun ω α => ResidueGeometry.lowDigits p (o + 1) (Sum.elim Z V α ω) :=
        polynomialIdentityGt hY fun _ => by omega
    have factorialBound := matrixInProof_352 (N := N + 1) hka
    have d₁ := distEqCard_2 hξ.2 Z (Sum.elim Z V) (fun _ => rfl) hZImpl hY hka ⟨o, ho⟩
    have d₂ := distEqCard_2 hAevalIffEval.2 (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Z α ω))
      (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Sum.elim Z V α ω)) (fun _ => rfl) hZ' hY' hka
          (Fin.last o)
    beta_reduce at d₁ d₂
    simp only [Fin.val_last] at d₁ d₂
    have m₁ := mulIdentity_2 hξ.2 _ hY hka ⟨o, ho⟩
    have m₂ := mulIdentity_2 hAevalIffEval.2 _ hY' hka (Fin.last o)
    beta_reduce at m₁ m₂
    have statement_eq_proof_type : ξ (Sum.elim Z V) (matrixInProof_393 a k s) (arithmeticAllDegreesForm_59 ⟨o, ho⟩ (elimInProof_120 (N + 1))) =
        finiteIndexInProof (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Sum.elim Z V α ω)) (matrixInProof_393 a k s)
          (arithmeticAllDegreesForm_59 (Fin.last o) (elimInProof_120 (N + 1))) := by
      rw [m₁, m₂]
      congr 1
      have z₁ := valueEqZero_708 hξ.2 _ _ hY factorialBound
      have z₂ := valueEqZero_708 hAevalIffEval.2 _ _ hY' factorialBound
      beta_reduce at z₁ z₂
      refine sumIdentity_404 (fun b => ξ (Sum.elim Z V) (matrixInProof_393 a k s) b)
        (fun b => finiteIndexInProof (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Sum.elim Z V α ω)) (matrixInProof_393 a k s) b)
        (fun b b' => hξ.2.add _ _ b b' hY factorialBound) (fun b b' => hAevalIffEval.2.add _ _ b b' hY' factorialBound)
            (z₁.trans z₂.symm) _ _
        (fun i => ?_) Finset.univ
      have c₁ := matrixIdentity_592 hξ.2 _ hY hka ⟨o, ho⟩ i
      have c₂ := matrixIdentity_592 hAevalIffEval.2 _ hY' hka (Fin.last o) i
      beta_reduce at c₁ c₂
      rw [c₁, c₂, singleIdentity_81, singleIdentity_81]
      have cf := matrixInProof_561 hka i (Finset.univ : Finset (A × Fin (m + 1)))
      have y₁ := valueEqZero_708 hξ.2 _ _ hY cf
      have y₂ := valueEqZero_708 hAevalIffEval.2 _ _ hY' cf
      beta_reduce at y₁ y₂
      refine sumIdentity_404 (fun b => ξ (Sum.elim Z V) (matrixInProof_677 a k s i Finset.univ) b)
        (fun b => finiteIndexInProof (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Sum.elim Z V α ω))
            (matrixInProof_677 a k s i Finset.univ) b)
        (fun b b' => hξ.2.add _ _ b b' hY cf) (fun b b' => hAevalIffEval.2.add _ _ b b' hY' cf)
            (y₁.trans y₂.symm) _ _
        (fun α => ?_) Finset.univ
      have r₁ := singleEqMatrix_3 hξ.2 _ _ hY cf α ⟨o, ho⟩
      have r₂ := singleEqMatrix_3 hAevalIffEval.2 _ _ hY' cf α (Fin.last o)
      beta_reduce at r₁ r₂
      rw [r₁, r₂]
      cases α with
      | none =>
        rw [matrixIdentity_786]
        have i₁ := zModIdentity_147 hξ.2 (Sum.elim Z V) hY (matrixInProof_420 a i) (.inl a) (by simp [matrixInProof_420])
          (Pi.single ((), ⟨o, ho⟩) 1)
        have i₂ := zModIdentity_147 hAevalIffEval.2 _ hY' (matrixInProof_420 a i) (.inl a) (by simp [matrixInProof_420])
            (Pi.single ((), Fin.last o) 1)
        beta_reduce at i₁ i₂
        rw [i₁.2, i₂.2, S.finsuppIdentity_3 ok.pf i₁.1 () ⟨o, ho⟩,
            S.finsuppIdentity_3 ok.pf i₂.1 () (Fin.last o),
          Fin.val_last, ← S.addIdentityFilterEq (le_refl (o + 1)) (by omega : o + 1 ≤ m + 1)]
        exact congrArg (S.G (gam U) (o + 1) (o + 1)) (funext fun ω => by
          simp only [Function.comp_apply, ResidueGeometry.polynomialIdentityEqZMod (by omega : o + 1 ≤ m + 1), map_sum,
              map_mul,
            map_intCast])
      | some j =>
        have leaf : DerivationMatrixPosValuationData (matrixInProof_184 k s (i, j)) := by
          refine ⟨.inr (i, j), .inl j.1, j.2, t' j.1 j.2,
              Sum.inr_ne_inl, by simp [matrixInProof_184], by simp [matrixInProof_184, k, s],
            fun β h₁ h₂ => ?_⟩
          cases β with
          | inl l =>
            have : j.1 ≠ l := fun e => h₂ (by rw [e])
            simp [matrixInProof_184, k, this]
          | inr b =>
            have : b ≠ (i, j) := fun e => h₁ (by rw [e])
            simp [matrixInProof_184, this]
        exact (coreInProof_95 o ho ξ finiteIndexInProof hξ hAevalIffEval (Sum.elim Z V)
            (Matrix.of fun _ : Unit => matrixInProof_184 k s (i, j)) hY
          (matrixGt_28 _ (.inr (i, j)) (by simp [matrixInProof_184])) leaf).symm
    rw [statement_eq_proof_type] at d₁
    set x := ξ Z (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s) (Pi.single ((), ⟨o, ho⟩) 1)
    set x' := finiteIndexInProof (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Z α ω))
        (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
      (Pi.single ((), Fin.last o) 1)
    set M := finiteIndexInProof (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Sum.elim Z V α ω)) (matrixInProof_393 a k s)
      (arithmeticAllDegreesForm_59 (Fin.last o) (elimInProof_120 (N + 1)))
    have triImpl : dist x' x ≤ dist x' M + dist x M :=
        (dist_triangle x' M x).trans_eq (by rw [dist_comm M x])
    have two : ∀ d d₁ d₂ C : ℝ, 0 ≤ d → 0 ≤ d₁ → 0 ≤ d₂ → d ≤ d₁ + d₂ → d₁ ^ 2 = C → d₂ ^ 2 = C →
        d ^ 2 ≤ 4 * C :=
      fun d d₁ d₂ C h h₁ h₂ h₃ e₁ e₂ => by nlinarith [sq_nonneg (d₁ - d₂)]
    exact two _ _ _ _ dist_nonneg dist_nonneg dist_nonneg triImpl d₂ d₁
  by_contra hNeInProof
  have hd : 0 < dist (finiteIndexInProof (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 :=
    pow_pos (dist_pos.2 hNeInProof) 2
  obtain ⟨N, hN⟩ := exists_nat_gt
    (4 * (((o : ℝ) + 1) * weightInner p (gam U) (gam U) * Fintype.card (A × Fin (m + 1))) /
      dist (finiteIndexInProof (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Z α ω))
          (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
        (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => arithmeticAllDegreesForm_48 a k s)
            (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2)
  rw [div_lt_iff₀ hd] at hN
  have e := key N
  rw [show ∀ c : ℝ, 4 * (((o : ℝ) + 1) * weightInner p (gam U) (gam U) * (c / (N + 1))) =
      4 * (((o : ℝ) + 1) * weightInner p (gam U) (gam U) * c) / (N + 1) from fun c => by ring,
    le_div_iff₀ (by positivity)] at e
  nlinarith

end Arithmetic.AllDegreesForm

module

public import P.GaussianGeometryEstimates.Ultralimits.IsBigOCompTendsto

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.ILeSqrtOfSqLeTheory
open UltrafilterFilterAtTopUniformOnData IndexOfDiscreteTheory

variable {R : UltrafilterFilterAtTopUniformOnData} {σ : Type} [Fintype σ] [DecidableEq σ]

def indepFunInProof_2 (Q : ℕ → ℕ) (T X : submoduleProjectiveVarieties) : submoduleProjectiveVarieties := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i

theorem locInProof_45 (Q : ℕ → ℕ) {T X : submoduleProjectiveVarieties} (locInProof_64 : ∀ i, Loc (T i)) (naturalInProof_3 : ∀ i, Loc (X i))
    (i : ℕ) : Loc (indepFunInProof_2 Q T X i) :=
  ((locInProof_64 i).evalEqZero (naturalInProof_3 i)).comp fun p : ℤ × ℤ => (Q i : ℤ) * (p.1 / Q i) + p.2 % Q i

theorem zMOD (Q : ℕ → ℕ) (T X : submoduleProjectiveVarieties) (i ω) :
    X i ω ≡ indepFunInProof_2 Q T X i ω [ZMOD Q i] := by
  simp [indepFunInProof_2, Int.ModEq]

theorem realZMODCondition_8 {Q : ℕ → ℕ} {X X₂ : submoduleProjectiveVarieties} (h : R.RealZMODCondition Q X₂ X) (T : submoduleProjectiveVarieties) :
    R.RealZMODCondition Q X₂ (indepFunInProof_2 Q T X) := by
  refine h.congr' (Eventually.of_forall fun i => ?_)
  congr 1; ext ω
  exact not_congr ⟨(·.trans (zMOD Q T X i ω)), (·.trans (zMOD Q T X i ω).symm)⟩

theorem realCondition_3 {Q : ℕ → ℕ} {X X₂ : submoduleProjectiveVarieties} (h : R.RealZMODCondition Q X₂ X) (T : submoduleProjectiveVarieties) :
    R.RealCondition_2 (indepFunInProof_2 Q T X₂) (indepFunInProof_2 Q T X) := by
  refine h.mono (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω e => hω ?_
  simp only [indepFunInProof_2, e.eq]

theorem realZMODCondition_4 (Q : ℕ → ℕ) (X : submoduleProjectiveVarieties) : R.RealZMODCondition Q X X :=
  R.zeroGt.congr' (Eventually.of_forall fun i => by simp [Int.ModEq])

theorem realZMODCondition {Q : ℕ → ℕ} {X X₂ : submoduleProjectiveVarieties} (h : R.RealZMODCondition Q X X₂) : R.RealZMODCondition Q X₂ X := by
  refine h.congr' (Eventually.of_forall fun i => ?_)
  congr 1; ext ω
  exact not_congr Int.modEq_comm

theorem realZMODConditionV {Q : ℕ → ℕ} {X Y Z : submoduleProjectiveVarieties} (h : R.RealZMODCondition Q X Y) (h' : R.RealZMODCondition Q Y Z) :
    R.RealZMODCondition Q X Z := by
  refine (h.add h').mono (fun _ => measureReal_nonneg) fun i =>
    (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc hω
  exact hω (hc.1.trans hc.2)

theorem indepFunInProof_3 {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : MixedSampleSpace → ℤ}
    {g : MixedSampleSpace → ι → ℤ} {g' : MixedSampleSpace → γ} (h : IndepFun f g productUniformMeasure) (F : (ι → ℤ) → γ)
    (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' productUniformMeasure := by
  obtain rfl : g' = F ∘ g := funext e
  exact h.comp measurable_id (measurable_of_countable F)

theorem locExpGt {τ : Type} [Fintype τ] {X T : submoduleProjectiveVarieties} {x} {V : τ → submoduleProjectiveVarieties} (hX : R.MeasureUniformOnCondition X x)
    (hT : R.MeasureUniformOnCondition T x) (l : ∀ β i, Loc (V β i)) (indepInProof_41 : R.ProdRealCondition X V)
    (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) productUniformMeasure)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.MeasureUniformOnCondition (indepFunInProof_2 Q T X) x ∧ R.ProdRealCondition (indepFunInProof_2 Q T X) V := by
  have hd := expGt_6 (R := R) (hQ.mono fun _ h => h.2)
  have locInProof_64 : ∀ i, Loc (T i) := hT.1 ()
  have naturalInProof_3 : ∀ i, Loc (X i) := hX.1 ()
  rw [show indepFunInProof_2 Q T X = coeffEqSupport Q • (fun i ω => T i ω / Q i) + fun i ω => X i ω % Q i by
    funext i ω; simp only [indepFunInProof_2, Pi.add_apply, mulIdentity_127, coeffEqSupport]]
  refine measureFIdentityFIdentity (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i)
    (fun i => (locInProof_64 i).comp (· / (Q i : ℤ))) (fun i => (naturalInProof_3 i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    ((((hT.measureGt.add hd).add ((fIdentityLocIff hX indepInProof_41).add hd))).mono'
      (Eventually.of_forall fun _ => valueNonneg_27 _ _) (hQ.mono fun i h => ?_))
  exact prodLeMeasure (locInProof_64 i) (naturalInProof_3 i) (ArithmeticProofFramework.ResidueGeometry.Loc.productSubmodules fun β => l β i) (x i) h.1 (hi i)

theorem updateInProof_9 {A : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 A z) (α : σ) {X : submoduleProjectiveVarieties}
    (hX : R.MeasureUniformOnCondition X (z α)) (hi : R.ProdRealCondition X fun β : {β // β ≠ α} => A β) :
    R.LocMeasureCondition_2 (Function.update A α X) z := by
  have h' := ((h.comp (Function.Embedding.subtype fun β => β ≠ α)).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h' using 1 <;> funext β <;> by_cases hβ : β = α
  all_goals first | (subst hβ; simp) | simp [hβ, Equiv.optionSubtypeNe_symm_of_ne hβ]

theorem updateInProof_10 {A : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 A z) (α : σ) {T : submoduleProjectiveVarieties}
    (hT : R.MeasureUniformOnCondition T (z α)) (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) productUniformMeasure) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.LocMeasureCondition_2 (Function.update A α (indepFunInProof_2 Q T (A α))) z := by
  obtain ⟨hs, hn⟩ := locExpGt (h.addGtLog α) hT (fun β : {β // β ≠ α} => h.1 β)
    (h.measureGtMono α Subtype.val fun β => β.2)
    (fun i => indepFunInProof_3 (hi i) (fun g => (g α, fun β : {β // β ≠ α} => g β)) fun _ => rfl) hQ
  exact updateInProof_9 h α hs hn

theorem updateInProof_11 {A : σ → submoduleProjectiveVarieties} {z} {α : σ} {X X' : submoduleProjectiveVarieties}
    (h : R.LocMeasureCondition_2 (Function.update A α X) z) (l : ∀ i, Loc (X' i)) (e : R.RealCondition_2 X X') :
    R.LocMeasureCondition_2 (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β i => by
    by_cases hβ : β = α
    · subst hβ; simpa using l i
    · simpa [hβ] using h.1 β i
  refine h.monoValueNonneg_2 l' (monoValueNonneg_3 h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · subst hβ; simpa using e
  · simpa [hβ] using RealCondition_2.reflImpl (R := R) (A β)

omit [Fintype σ] in
theorem piecewiseIdentity {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → submoduleProjectiveVarieties)
    (X : submoduleProjectiveVarieties) : s.piecewise (Function.update C α X) A = s.piecewise C A := by
  funext β
  by_cases hβ : β ∈ s
  · simp [hβ, Function.update_of_ne (ne_of_mem_of_not_mem hβ hα)]
  · simp [hβ]

theorem insertPiecewise {A C : σ → submoduleProjectiveVarieties} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.LocMeasureCondition_2 (s.piecewise C A) z) {T : submoduleProjectiveVarieties} (hT : R.MeasureUniformOnCondition T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) productUniformMeasure) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : submoduleProjectiveVarieties}
    (naturalInProof_3 : ∀ i, Loc (X i)) (hX : R.RealZMODCondition Q (A α) X) :
    ∀ s ⊆ insert α t, R.LocMeasureCondition_2 (s.piecewise (Function.update C α (indepFunInProof_2 Q T X)) A) z := by
  intro s hs
  by_cases hα : α ∈ s
  · have hs' : s.erase α ⊆ t := fun β hβ =>
      (Finset.mem_insert.1 (hs (Finset.mem_of_mem_erase hβ))).resolve_left
        (Finset.ne_of_mem_erase hβ)
    have hg := updateInProof_10 (h _ hs') α (by simpa using hT) (Q := Q)
      (fun i => indepFunInProof_3 (hi i)
        (fun g β => if β ∈ s.erase α then g (.inl β) else g (.inr β))
        fun ω => by funext β; by_cases hb : β ∈ s.erase α <;> simp [hb]) (by simpa using hQ)
    convert updateInProof_11 hg (locInProof_45 Q (hT.1 ()) naturalInProof_3)
      (realCondition_3 (by simpa using hX) T) using 2
    funext β
    by_cases hb : β = α
    · subst hb; simp [hα]
    · by_cases hbs : β ∈ s <;> simp [hb, hbs]
  · rw [piecewiseIdentity hα]
    exact h s fun β hβ => (Finset.mem_insert.1 (hs hβ)).resolve_left fun e => hα (e ▸ hβ)

theorem locSubsetPiecewise {Z Z₂ : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (h₂ : R.LocMeasureCondition_2 Z₂ z)
    (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.RealZMODCondition (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → submoduleProjectiveVarieties, (∀ α i, Loc (C α i)) ∧ (∀ α, R.RealZMODCondition (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.LocMeasureCondition_2 (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.LocMeasureCondition_2 (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => realZMODCondition_4 _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rw [Finset.subset_empty.1 hs, Finset.piecewise_empty] <;> assumption
  | @insert α t hα ih =>
    obtain ⟨C, hLinearMapEqInfLeLeft, mvPolynomialBound, h₁, h₂'⟩ := ih
    obtain ⟨T, hT, hTi⟩ := indepFunGt (Z := Sum.elim C (Sum.elim Z Z₂))
      (by rintro (γ | γ | γ) i; exacts [hLinearMapEqInfLeLeft γ i, h.1 γ i, h₂.1 γ i]) (h.2.1 α)
    refine ⟨Function.update C α (indepFunInProof_2 (Q α) T (Z α)), fun β i => ?_, fun β => ?_,
      insertPiecewise h₁ hT (fun i => indepFunInProof_3 (hTi i)
        (fun g => Sum.elim (g ∘ .inl) (g ∘ .inr ∘ .inl)) fun ω => by funext β; rcases β <;> rfl)
        (hQ α) (h.1 α) (realZMODCondition_4 _ _),
      insertPiecewise h₂' hT (fun i => indepFunInProof_3 (hTi i)
        (fun g => Sum.elim (g ∘ .inl) (g ∘ .inr ∘ .inr)) fun ω => by funext β; rcases β <;> rfl)
        (hQ α) (h.1 α) (realZMODCondition (hc α))⟩
    · by_cases hb : β = α
      · subst hb; simpa using locInProof_45 (Q β) (hT.1 ()) (h.1 β) i
      · simpa [hb] using hLinearMapEqInfLeLeft β i
    · by_cases hb : β = α
      · subst hb; simpa using realZMODCondition_8 (realZMODCondition_4 (R := R) (Q β) (Z β)) T
      · simpa [hb] using mvPolynomialBound β

end ArithmeticProofFramework.Ultralimits.ILeSqrtOfSqLeTheory

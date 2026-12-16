import P.EffectiveAbelianVarieties.ThetaCharacteristics.ComputablePredGtGetD
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.EffectiveForm

private theorem evalIdentity_476 (t : ComputableAlgebraicNumbers.VarNatNegPairCases) : ∃ s : AlgebraicNumberSetting.VarNatNegPairCases, s.encodeBound_2 = t.encodeBound_2 ∧
    ∀ (Ω : Type) [Field Ω] (v : ℕ → Ω), s.eval v = t.eval v := by
  induction t with
  | var i => exact ⟨.var i, rfl, fun _ _ _ => rfl⟩
  | nat i => exact ⟨.nat i, rfl, fun _ _ _ => rfl⟩
  | add a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.add a b, by simp only [ComputableAlgebraicNumbers.VarNatNegPairCases.encodeBound_2, AlgebraicNumberSetting.VarNatNegPairCases.encodeBound_2, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | mul a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.mul a b, by simp only [ComputableAlgebraicNumbers.VarNatNegPairCases.encodeBound_2, AlgebraicNumberSetting.VarNatNegPairCases.encodeBound_2, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | neg a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.neg a, by simp only [ComputableAlgebraicNumbers.VarNatNegPairCases.encodeBound_2, AlgebraicNumberSetting.VarNatNegPairCases.encodeBound_2, h], fun _ _ _ => congrArg _ (h' ..)⟩
  | inv a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.inv a, by simp only [ComputableAlgebraicNumbers.VarNatNegPairCases.encodeBound_2, AlgebraicNumberSetting.VarNatNegPairCases.encodeBound_2, h], fun _ _ _ => congrArg _ (h' ..)⟩

private theorem encodeBoundIffIsSaturated (φ : ComputableAlgebraicNumbers.BaseIntNotPairCases) : ∃ ψ : AlgebraicNumberSetting.BaseIntNotPairCases, ψ.encodeBound_2 = φ.encodeBound_2 ∧
    ∀ (p : ℕ) [Fact p.Prime] v, ψ.IsSaturatedImpl p v ↔ φ.IsSaturatedImpl p v := by
  induction φ with
  | eq a b =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro (evalIdentity_476 a) (evalIdentity_476 b)
    exact ⟨.eq a b, by simp only [ComputableAlgebraicNumbers.BaseIntNotPairCases.encodeBound_2, AlgebraicNumberSetting.BaseIntNotPairCases.encodeBound_2, h, k],
      fun _ _ _ => by simp only [ComputableAlgebraicNumbers.BaseIntNotPairCases.IsSaturatedImpl, AlgebraicNumberSetting.BaseIntNotPairCases.IsSaturatedImpl, h', k']⟩
  | base a =>
    obtain ⟨a, h, h'⟩ := evalIdentity_476 a
    exact ⟨.base a, by simp only [ComputableAlgebraicNumbers.BaseIntNotPairCases.encodeBound_2, AlgebraicNumberSetting.BaseIntNotPairCases.encodeBound_2, h],
      fun _ _ _ => by simp only [ComputableAlgebraicNumbers.BaseIntNotPairCases.IsSaturatedImpl, AlgebraicNumberSetting.BaseIntNotPairCases.IsSaturatedImpl, h']⟩
  | int a =>
    obtain ⟨a, h, h'⟩ := evalIdentity_476 a
    exact ⟨.int a, by simp only [ComputableAlgebraicNumbers.BaseIntNotPairCases.encodeBound_2, AlgebraicNumberSetting.BaseIntNotPairCases.encodeBound_2, h],
      fun _ _ _ => by simp only [ComputableAlgebraicNumbers.BaseIntNotPairCases.IsSaturatedImpl, AlgebraicNumberSetting.BaseIntNotPairCases.IsSaturatedImpl, h']⟩
  | not a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.not a, by simp only [ComputableAlgebraicNumbers.BaseIntNotPairCases.encodeBound_2, AlgebraicNumberSetting.BaseIntNotPairCases.encodeBound_2, h],
      fun _ _ _ => by simp only [ComputableAlgebraicNumbers.BaseIntNotPairCases.IsSaturatedImpl, AlgebraicNumberSetting.BaseIntNotPairCases.IsSaturatedImpl, h']⟩
  | and a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.and a b, by simp only [ComputableAlgebraicNumbers.BaseIntNotPairCases.encodeBound_2, AlgebraicNumberSetting.BaseIntNotPairCases.encodeBound_2, h, k],
      fun _ _ _ => by simp only [ComputableAlgebraicNumbers.BaseIntNotPairCases.IsSaturatedImpl, AlgebraicNumberSetting.BaseIntNotPairCases.IsSaturatedImpl, h', k']⟩
  | ex a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.ex a, by simp only [ComputableAlgebraicNumbers.BaseIntNotPairCases.encodeBound_2, AlgebraicNumberSetting.BaseIntNotPairCases.encodeBound_2, h],
      fun _ _ _ => by simp only [ComputableAlgebraicNumbers.BaseIntNotPairCases.IsSaturatedImpl, AlgebraicNumberSetting.BaseIntNotPairCases.IsSaturatedImpl, h']⟩
  | supportEqAlgebraMap l a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.supportEqAlgebraMap l a, by simp only [ComputableAlgebraicNumbers.BaseIntNotPairCases.encodeBound_2, AlgebraicNumberSetting.BaseIntNotPairCases.encodeBound_2, h],
      fun _ _ _ => by simp only [ComputableAlgebraicNumbers.BaseIntNotPairCases.IsSaturatedImpl, AlgebraicNumberSetting.BaseIntNotPairCases.IsSaturatedImpl, h']⟩

private theorem evalIdentity_269 (t : AlgebraicNumberSetting.VarNatNegPairCases) : ∃ s : ComputableAlgebraicNumbers.VarNatNegPairCases, s.encodeBound_2 = t.encodeBound_2 ∧
    ∀ (Ω : Type) [Field Ω] (v : ℕ → Ω), s.eval v = t.eval v := by
  induction t with
  | var i => exact ⟨.var i, rfl, fun _ _ _ => rfl⟩
  | nat i => exact ⟨.nat i, rfl, fun _ _ _ => rfl⟩
  | add a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.add a b, by simp only [AlgebraicNumberSetting.VarNatNegPairCases.encodeBound_2, ComputableAlgebraicNumbers.VarNatNegPairCases.encodeBound_2, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | mul a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.mul a b, by simp only [AlgebraicNumberSetting.VarNatNegPairCases.encodeBound_2, ComputableAlgebraicNumbers.VarNatNegPairCases.encodeBound_2, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | neg a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.neg a, by simp only [AlgebraicNumberSetting.VarNatNegPairCases.encodeBound_2, ComputableAlgebraicNumbers.VarNatNegPairCases.encodeBound_2, h], fun _ _ _ => congrArg _ (h' ..)⟩
  | inv a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.inv a, by simp only [AlgebraicNumberSetting.VarNatNegPairCases.encodeBound_2, ComputableAlgebraicNumbers.VarNatNegPairCases.encodeBound_2, h], fun _ _ _ => congrArg _ (h' ..)⟩

private theorem encodeBoundIffIsSaturated_2 (φ : AlgebraicNumberSetting.BaseIntNotPairCases) : ∃ ψ : ComputableAlgebraicNumbers.BaseIntNotPairCases, ψ.encodeBound_2 = φ.encodeBound_2 ∧
    ∀ (p : ℕ) [Fact p.Prime] v, ψ.IsSaturatedImpl p v ↔ φ.IsSaturatedImpl p v := by
  induction φ with
  | eq a b =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro (evalIdentity_269 a) (evalIdentity_269 b)
    exact ⟨.eq a b, by simp only [AlgebraicNumberSetting.BaseIntNotPairCases.encodeBound_2, ComputableAlgebraicNumbers.BaseIntNotPairCases.encodeBound_2, h, k],
      fun _ _ _ => by simp only [AlgebraicNumberSetting.BaseIntNotPairCases.IsSaturatedImpl, ComputableAlgebraicNumbers.BaseIntNotPairCases.IsSaturatedImpl, h', k']⟩
  | base a =>
    obtain ⟨a, h, h'⟩ := evalIdentity_269 a
    exact ⟨.base a, by simp only [AlgebraicNumberSetting.BaseIntNotPairCases.encodeBound_2, ComputableAlgebraicNumbers.BaseIntNotPairCases.encodeBound_2, h],
      fun _ _ _ => by simp only [AlgebraicNumberSetting.BaseIntNotPairCases.IsSaturatedImpl, ComputableAlgebraicNumbers.BaseIntNotPairCases.IsSaturatedImpl, h']⟩
  | int a =>
    obtain ⟨a, h, h'⟩ := evalIdentity_269 a
    exact ⟨.int a, by simp only [AlgebraicNumberSetting.BaseIntNotPairCases.encodeBound_2, ComputableAlgebraicNumbers.BaseIntNotPairCases.encodeBound_2, h],
      fun _ _ _ => by simp only [AlgebraicNumberSetting.BaseIntNotPairCases.IsSaturatedImpl, ComputableAlgebraicNumbers.BaseIntNotPairCases.IsSaturatedImpl, h']⟩
  | not a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.not a, by simp only [AlgebraicNumberSetting.BaseIntNotPairCases.encodeBound_2, ComputableAlgebraicNumbers.BaseIntNotPairCases.encodeBound_2, h],
      fun _ _ _ => by simp only [AlgebraicNumberSetting.BaseIntNotPairCases.IsSaturatedImpl, ComputableAlgebraicNumbers.BaseIntNotPairCases.IsSaturatedImpl, h']⟩
  | and a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.and a b, by simp only [AlgebraicNumberSetting.BaseIntNotPairCases.encodeBound_2, ComputableAlgebraicNumbers.BaseIntNotPairCases.encodeBound_2, h, k],
      fun _ _ _ => by simp only [AlgebraicNumberSetting.BaseIntNotPairCases.IsSaturatedImpl, ComputableAlgebraicNumbers.BaseIntNotPairCases.IsSaturatedImpl, h', k']⟩
  | ex a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.ex a, by simp only [AlgebraicNumberSetting.BaseIntNotPairCases.encodeBound_2, ComputableAlgebraicNumbers.BaseIntNotPairCases.encodeBound_2, h],
      fun _ _ _ => by simp only [AlgebraicNumberSetting.BaseIntNotPairCases.IsSaturatedImpl, ComputableAlgebraicNumbers.BaseIntNotPairCases.IsSaturatedImpl, h']⟩
  | supportEqAlgebraMap l a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.supportEqAlgebraMap l a, by simp only [AlgebraicNumberSetting.BaseIntNotPairCases.encodeBound_2, ComputableAlgebraicNumbers.BaseIntNotPairCases.encodeBound_2, h],
      fun _ _ _ => by simp only [AlgebraicNumberSetting.BaseIntNotPairCases.IsSaturatedImpl, ComputableAlgebraicNumbers.BaseIntNotPairCases.IsSaturatedImpl, h']⟩

theorem ComputableAlgebraicNumbers.EffectiveFormImpl.satOfEq [Primcodable AlgebraicNumberSetting.AlgebraicNumbers] {e : AlgebraicNumberSetting.primeAlgebraicNumbers} (h : ComputableAlgebraicNumbers.EffectiveFormImpl e) : AlgebraicNumberSetting.ComputableAlgebraicNumbersSatData e :=
  ⟨h.add, h.mul, h.sat.of_eq fun _ => exists_congr fun _ =>
    ⟨fun ⟨φ, a, b⟩ => (encodeBoundIffIsSaturated φ).imp fun _ k => ⟨k.1.trans a, (k.2 ..).2 b⟩,
      fun ⟨φ, a, b⟩ => (encodeBoundIffIsSaturated_2 φ).imp fun _ k => ⟨k.1.trans a, (k.2 ..).2 b⟩⟩⟩

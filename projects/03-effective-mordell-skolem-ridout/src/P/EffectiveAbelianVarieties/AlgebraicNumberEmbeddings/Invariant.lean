import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbers3

namespace AllData.C2Impl

open NumberField IntermediateField AlgebraicNumberSetting
section
variable (k : Type) [Field k] [NumberField k] [Algebra k AlgebraicNumbers]

theorem detIdentityLeM : IsGalois k AlgebraicNumbers := by
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure k AlgebraicNumbers := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  exact IsAlgClosure.isGalois k AlgebraicNumbers

instance : SMulCommClass (AlgebraicNumbers ≃ₐ[k] AlgebraicNumbers) (𝓞 k) (𝓞 AlgebraicNumbers) := ⟨fun g a x => RingOfIntegers.ext (by
  rw [Algebra.smul_def, Algebra.smul_def]
  change g (algebraMap k AlgebraicNumbers a * x) = algebraMap k AlgebraicNumbers a * g x
  rw [map_mul, g.commutes])⟩

theorem invariant : Algebra.IsInvariant (𝓞 k) (𝓞 AlgebraicNumbers) (AlgebraicNumbers ≃ₐ[k] AlgebraicNumbers) := ⟨fun x hx => by
  have := detIdentityLeM k
  have h1 : (x : AlgebraicNumbers) ∈ (⊥ : IntermediateField k AlgebraicNumbers) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, mem_fixedField_iff]
    exact fun g _ => congrArg Subtype.val (hx g)
  obtain ⟨q, hq⟩ := mem_bot.1 h1
  have h2 : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (algebraMap k AlgebraicNumbers).toIntAlgHom (algebraMap k AlgebraicNumbers).injective).1
      (hq ▸ x.isIntegral_coe : IsIntegral ℤ (algebraMap k AlgebraicNumbers q))
  exact ⟨⟨q, h2⟩, RingOfIntegers.ext hq⟩⟩

theorem algebraicNumbersEqConj (P Q : Ideal (𝓞 AlgebraicNumbers)) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) :
    ∃ g : AlgebraicNumbers ≃ₐ[k] AlgebraicNumbers, ∀ x : 𝓞 AlgebraicNumbers, x ∈ Q ↔ g • x ∈ P := by
  have := detIdentityLeM k
  have := invariant k
  let _ : TopologicalSpace (𝓞 AlgebraicNumbers) := ⊥
  have : DiscreteTopology (𝓞 AlgebraicNumbers) := ⟨rfl⟩
  have : ContinuousSMul (AlgebraicNumbers ≃ₐ[k] AlgebraicNumbers) (𝓞 AlgebraicNumbers) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := k) (x : AlgebraicNumbers) using 2
    ext g
    exact RingOfIntegers.ext_iff
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := AlgebraicNumbers ≃ₐ[k] AlgebraicNumbers) P Q h
  exact ⟨g⁻¹, fun x => by rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]⟩

variable {p : ℕ} [hp : Fact p.Prime] (e : AlgebraicNumbers →+* PadicAlgCl p)
end

variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime] {e : AlgebraicNumbers →+* PadicAlgCl p} {e' : AlgebraicNumbers →+* PadicAlgCl p'}
end AllData.C2Impl

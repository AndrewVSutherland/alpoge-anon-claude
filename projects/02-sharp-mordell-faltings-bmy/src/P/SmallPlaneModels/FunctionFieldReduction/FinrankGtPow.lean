module
public import P.SmallPlaneModels.FunctionFieldReduction.AlgebraMapIdentity

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}

theorem submoduleEqTop_24 [submoduleInProof_4 cardFactorial FrameCondition] {K : Type} [Field K] [Algebra K L] {x : L}
    (hx : Transcendental cardFactorial (R.existsPresheafStalk x))
    (hK : adjoin cardFactorial (Set.range fun f : K => R.existsPresheafStalk (algebraMap K L f)) = ⊤) :
    Submodule.span cardFactorial⟮R.existsPresheafStalk x⟯ (Set.range fun f : K => R.existsPresheafStalk (algebraMap K L f)) = ⊤ := by
  have := finiteDimensionalInProof hx
  set S := Set.range fun f : K => R.existsPresheafStalk (algebraMap K L f)
  have hmul : ∀ {a b : FrameCondition}, a ∈ S → b ∈ S → a * b ∈ S := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    by_cases hf : algebraMap K L f ∈ R.W
    · by_cases hg : algebraMap K L g ∈ R.W
      · exact ⟨f * g, by dsimp only; rw [map_mul, R.huHcardIdentity_2 hf hg]⟩
      · exact ⟨0, by simp [R.valueEqZero_116 hg]⟩
    · exact ⟨0, by simp [R.valueEqZero_116 hf]⟩
  have honeImpl : (1 : FrameCondition) ∈ S := ⟨1, by simp⟩
  let M : Submonoid FrameCondition := ⟨⟨S, hmul⟩, honeImpl⟩
  have htop : adjoin cardFactorial⟮R.existsPresheafStalk x⟯ S = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ adjoin cardFactorial S := hK ▸ IntermediateField.mem_top
    have hle : adjoin cardFactorial S ≤ (adjoin cardFactorial⟮R.existsPresheafStalk x⟯ S).restrictScalars cardFactorial :=
      adjoin_le_iff.2 fun s hs => subset_adjoin _ S hs
    exact hle hz
  have h := congrArg (fun E => Subalgebra.toSubmodule E.toSubalgebra) htop
  rw [adjoin_toSubalgebra_of_isAlgebraic fun s _ => Algebra.IsAlgebraic.isAlgebraic s,
    Algebra.adjoin_eq_span, show S = (M : Set FrameCondition) from rfl, Submonoid.closure_eq] at h
  exact h

theorem MemTranscendentalTranscendentalData.algebraMapGt_27 [submoduleInProof_4 cardFactorial FrameCondition] {K : Type} [Field K] [Algebra K L] {x : K}
    (hx : R.MemTranscendentalTranscendentalData (algebraMap K L x))
    (hK : adjoin cardFactorial (Set.range fun f : K => R.existsPresheafStalk (algebraMap K L f)) = ⊤) :
    ∃ (n : ℕ) (y : Fin (n + 1) → K), R.OrthonormalCondition (algebraMap K L x) fun j => algebraMap K L (y j) := by
  have := finiteDimensionalInProof hx.transcendental
  set S := Set.range fun f : K => R.existsPresheafStalk (algebraMap K L f)
  obtain ⟨b, hbSImpl, hspanImpl, hli⟩ := exists_linearIndependent cardFactorial⟮R.existsPresheafStalk (algebraMap K L x)⟯ S
  have hfin : Finite b := hli.finite
  have hNeInProof : Nonempty b := by
    by_contra hb
    rw [not_nonempty_iff, Set.isEmpty_coe_sort] at hb
    have h := hspanImpl.trans (submoduleEqTop_24 hx.transcendental hK)
    rw [hb, Submodule.span_empty] at h
    exact bot_ne_top h
  obtain ⟨n, hn⟩ : ∃ n, Nat.card b = n + 1 := Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  let e : Fin (n + 1) ≃ b := ((Finite.equivFin b).trans (finCongr hn)).symm
  let y : Fin (n + 1) → K := fun j => (hbSImpl (e j).2).choose
  have hy : (fun j => R.existsPresheafStalk (algebraMap K L (y j))) = fun j => ((e j : b) : FrameCondition) :=
    funext fun j => (hbSImpl (e j).2).choose_spec
  refine ⟨n, y, hx, fun j => ?_, ?_, ?_⟩
  · by_contra h
    have h0 := hli.ne_zero (e j)
    rw [← congrFun hy j, R.valueEqZero_116 h] at h0
    exact h0 rfl
  · rw [hy]
    exact hli.comp e e.injective
  · rw [hy, show (fun j => ((e j : b) : FrameCondition)) = Subtype.val ∘ e from rfl, Set.range_comp, e.range_eq_univ,
      Set.image_univ, Subtype.range_coe, hspanImpl]
    exact submoduleEqTop_24 hx.transcendental hK

theorem MemTranscendentalTranscendentalData.existsMatrixFinrank_2 [submoduleInProof_4 cardFactorial FrameCondition] {x : L} (hx : R.MemTranscendentalTranscendentalData x) :
    ∃ (n : ℕ) (y : Fin (n + 1) → L), R.OrthonormalCondition x y := by
  obtain ⟨n, y, h⟩ := MemTranscendentalTranscendentalData.algebraMapGt_27 (K := L) (x := x)
    (by rwa [Algebra.algebraMap_self, RingHom.id_apply]) (by
    rw [eq_top_iff]
    intro z _
    obtain ⟨f, -, rfl⟩ := R.bIdentity_7 z
    exact subset_adjoin _ _ ⟨f, by simp only [Algebra.algebraMap_self, RingHom.id_apply]⟩)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  exact ⟨n, y, h⟩

theorem AlgebraMapGenusIdentityGenusSpanEq.existsMatrixFinrank_2 [submoduleInProof_4 cardFactorial FrameCondition] {K : Type} [Field K] [Algebra K L] (h : R.AlgebraMapGenusIdentityGenusSpanEq K) :
    ∃ (x : K) (n : ℕ) (y : Fin (n + 1) → K), R.OrthonormalCondition (algebraMap K L x) fun j => algebraMap K L (y j) := by
  obtain ⟨x, hx⟩ := h.algebraMapInProof_15
  exact ⟨x, hx.algebraMapGt_27 h.intermediateFieldEqTop⟩

theorem MemTranscendentalTranscendentalData.finrankGtPow [submoduleInProof_4 cardFactorial FrameCondition] {x y : L} (hx : R.MemTranscendentalTranscendentalData x) (hy : y ∈ R.W)
    (hgen : adjoin cardFactorial {R.existsPresheafStalk x, R.existsPresheafStalk y} = ⊤) :
    R.OrthonormalCondition x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ) := by
  have := finiteDimensionalInProof hx.transcendental
  have htop : cardFactorial⟮R.existsPresheafStalk x⟯⟮R.existsPresheafStalk y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := cardFactorial), adjoin_simple_adjoin_simple]
    exact hgen
  have hint : IsIntegral cardFactorial⟮R.existsPresheafStalk x⟯ (R.existsPresheafStalk y) := .of_finite _ _
  have hdegImpl : (minpoly cardFactorial⟮R.existsPresheafStalk x⟯ (R.existsPresheafStalk y)).natDegree = finrank k⟮x⟯ L := by
    rw [← adjoin.finrank hint, htop, finrank_top', hx.finrank_eq]
  have hli : LinearIndependent cardFactorial⟮R.existsPresheafStalk x⟯ fun j : Fin (finrank k⟮x⟯ L) => R.existsPresheafStalk y ^ (j : ℕ) := by
    rw [← hdegImpl]
    exact linearIndependent_pow _
  have hres : (fun j : Fin (finrank k⟮x⟯ L) => R.existsPresheafStalk (y ^ (j : ℕ))) =
      fun j : Fin (finrank k⟮x⟯ L) => R.existsPresheafStalk y ^ (j : ℕ) :=
    funext fun j => R.powIdentity_31 _ _
  refine ⟨hx, fun j => pow_mem hy _, ?_, ?_⟩
  · rw [hres]
    exact hli
  · rw [hres]
    exact hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hx.finrank_eq])

theorem MemTranscendentalTranscendentalData.finrankGtPow_2 [submoduleInProof_4 cardFactorial FrameCondition] {x : L} (hx : R.MemTranscendentalTranscendentalData x)
    (hs : CoeffSubfieldCondition cardFactorial (R.existsPresheafStalk x)) :
    ∃ y ∈ R.W, R.OrthonormalCondition x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ) := by
  have := finiteDimensionalInProof hx.transcendental
  have : Algebra.IsSeparable cardFactorial⟮R.existsPresheafStalk x⟯ FrameCondition := hs.2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element cardFactorial⟮R.existsPresheafStalk x⟯ FrameCondition
  obtain ⟨y, hy, rfl⟩ := R.bIdentity_7 α
  refine ⟨y, hy, hx.finrankGtPow hy ?_⟩
  rw [← adjoin_simple_adjoin_simple, hα, restrictScalars_top]

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction

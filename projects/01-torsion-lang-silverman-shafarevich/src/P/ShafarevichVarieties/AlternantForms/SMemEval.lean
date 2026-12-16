import P.ShafarevichVarieties.AlternantForms.Tangent2

noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.matrixCondition_9
variable {s N d : ℕ} {A : Type} [CommRing A]
theorem inrGtEqMatrix (G : Fin (s + 1) → AddSubmonoidSubmoduleCarrier N A) (j : Fin (s + 1)) (u : AddSubmonoidSubmoduleCarrier N A) : inrGt_2 (Function.update G j u) =
    ((Matrix.of fun j l => rename (fun i => (l, i)) (G j) : Matrix _ _ (LieSubmoduleSubmoduleCondition_2 s N A)).updateRow j fun l => rename (fun i => (l, i)) u).det := by
  refine congrArg Matrix.det (Matrix.ext fun j' l => ?_)
  by_cases e : j' = j
  · subst e
    simp
  · simp [Matrix.updateRow_ne e, Function.update_of_ne e]
theorem inrGtIdentity (G : Fin (s + 1) → AddSubmonoidSubmoduleCarrier N A) (j : Fin (s + 1)) (u : AddSubmonoidSubmoduleCarrier N A) {v : AddSubmonoidSubmoduleCarrier N A} (h : v ∈ Submodule.span A (Set.range G)) :
    ∃ c : A, inrGt_2 (Function.update G j (u + v)) = inrGt_2 (Function.update G j u) + C c * inrGt_2 G := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 h
  refine ⟨c j, ?_⟩
  rw [inrGtEqMatrix, inrGtEqMatrix, inrGt_2, ← smul_eq_mul, ← Matrix.det_updateRow_sum _ j fun i => (C (c i) : LieSubmoduleSubmoduleCondition_2 s N A), ← Matrix.det_updateRow_add]
  refine congrArg (fun r => (Matrix.updateRow _ j r).det) (funext fun l => ?_)
  simp [smul_eq_C_mul]
theorem arithmeticActionIsHomogeneous (Y : Matrix (Fin N) (Fin N) A) {f : AddSubmonoidSubmoduleCarrier N A} (h : f.IsHomogeneous d) (p : 0 < d) : (arithmeticActionImpl Y f).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => by
    have := ((isHomogeneous_X A j).mul (h.pderiv (i := i))).C_mul (Y i j)
    rwa [Nat.add_sub_cancel' p] at this
theorem arithmeticActionIdentity_5 (Y : Matrix (Fin N) (Fin N) A) (f g : AddSubmonoidSubmoduleCarrier N A) : arithmeticActionImpl Y (f + g) = arithmeticActionImpl Y f + arithmeticActionImpl Y g := by
  simp only [arithmeticActionImpl, map_add, mul_add, Finset.sum_add_distrib]
theorem actIdentity (Y : Matrix (Fin N) (Fin N) A) (a : A) (f : AddSubmonoidSubmoduleCarrier N A) : arithmeticActionImpl Y (a • f) = a • arithmeticActionImpl Y f := by
  simp only [arithmeticActionImpl, Derivation.map_smul, mul_smul_comm, Finset.smul_sum]
theorem addIdentity_524 (Y Z : Matrix (Fin N) (Fin N) A) (a : A) (F : LieSubmoduleSubmoduleCondition_2 s N A) : instMulActionInProof (Y + a • Z) F = instMulActionInProof Y F + C a * instMulActionInProof Z F := by
  simp only [instMulActionInProof, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem sMemEval (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) (st : IdealInrBoundCondition) (ms : AevalCondition_4) (tb : ElimInrCoeffCondition) (pb : IsHomogeneousInrGtCondition) (matrixInProof : EtaleCoordinatesSourceCondition_2) : TangentImpl := by
  intro s N n d a b k E _ _ _ _ F D aMemIntermediateField ⟨e, g, h1, h2, h3⟩
  obtain ⟨G, iooCarrier, hG⟩ := matrixInProof s N n d a b E F aMemIntermediateField
  have supportEqUpdate : ∀ (f : AddSubmonoidSubmoduleCarrier N E) α, (coeffIdentity_6 D f).coeff α = D (f.coeff α) := fun f => ((constantCoeffEqAdd N E f).2.2.2.2.2.2.2.2.2 k D).1
  obtain ⟨⟨ε, -, hε⟩, tb⟩ := tb s N d
  have hT := (tb E F aMemIntermediateField.valueEqZero_17).1
  have hIsHomogeneousEqEventuallyAll : ∀ β, valueEqZero_11 d (supportMonomial_4 D F) β = coeffIdentity_6 D (valueEqZero_11 d F β) := fun β => MvPolynomial.ext _ _ fun α => by
    rw [hε, supportEqUpdate, hε, ((ms s N E F).2.2.2.2.2.2.2.2.2 k D).1]
  have : ∀ i, ∃ c : Fin N → E, ∀ l, g i l - X l ^ e * ∑ j, C (c j) * X j ∈ colLeSpan d F := fun i => by
    obtain ⟨f, p, q⟩ := aMemIntermediateField.nice.2.2.1 e (g i) (h1 i) (h2 i)
    have p : f ∈ homogeneousSubmodule (Fin N) E 1 := p
    rw [homogeneousSubmodule_one_eq_span_X] at p
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 p
    exact ⟨c, by simpa only [smul_eq_C_mul, colLeSpan] using q⟩
  choose Y hY using this
  have m1 : ∀ β, coeffIdentity_6 D (valueEqZero_11 d F β) - arithmeticActionImpl (.of Y) (valueEqZero_11 d F β) ∈ Submodule.span E (Set.range G) := fun β => by
    refine (hG _).2 ⟨?_, (((constantCoeffEqAdd N E _).2.2.2.2.2.2.2.2.2 k D).2.1 d (hT β)).sub (arithmeticActionIsHomogeneous _ (hT β) aMemIntermediateField.pos)⟩
    rw [colLeSpan, ← (st N E _).2.1]
    refine fun l => ⟨e, ?_⟩
    have p : ∑ i, pderiv i (valueEqZero_11 d F β) * g i l - X l ^ e * valueEqZero_11 d (supportMonomial_4 D F) β ∈ colLeSpan d F := h3 β l
    show _ ∈ colLeSpan d F
    convert (colLeSpan d F).sub_mem ((colLeSpan d F).sum_mem fun i (_ : i ∈ Finset.univ) => (colLeSpan d F).mul_mem_left (pderiv i (valueEqZero_11 d F β)) (hY i l)) p using 1
    rw [hIsHomogeneousEqEventuallyAll]
    simp only [mul_sub, Finset.sum_sub_distrib, arithmeticActionImpl, Finset.mul_sum, Matrix.of_apply, sub_sub_sub_cancel_left]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have hh : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
  obtain ⟨-, -, p3Impl, primrecGtPair, -, -, -, powBoundInProof_23, hSqrtEqMulNonneg_2⟩ := pb s N d E G hh
  rw [← iooCarrier] at p3Impl primrecGtPair powBoundInProof_23 hSqrtEqMulNonneg_2
  have prodEqMul : ∀ f ∈ Submodule.span E (Set.range (valueEqZero_11 d F)), f ∈ Submodule.span E (Set.range G) ∧ coeffIdentity_6 D f - arithmeticActionImpl (.of Y) f ∈ Submodule.span E (Set.range G) := fun f m => by
    induction m using Submodule.span_induction with
    | mem x h => obtain ⟨β, rfl⟩ := h; exact ⟨p3Impl β, m1 β⟩
    | zero => exact ⟨zero_mem _, by simp [coeffIdentity_6, arithmeticActionImpl]⟩
    | add x y _ _ p q =>
      refine ⟨add_mem p.1 q.1, ?_⟩
      have : coeffIdentity_6 D (x + y) = coeffIdentity_6 D x + coeffIdentity_6 D y := MvPolynomial.ext _ _ fun α => by simp [supportEqUpdate]
      rw [this, arithmeticActionIdentity_5, add_sub_add_comm]
      exact add_mem p.2 q.2
    | smul c x _ p =>
      refine ⟨Submodule.smul_mem _ c p.1, ?_⟩
      have : coeffIdentity_6 D (c • x) = c • coeffIdentity_6 D x + D c • x := MvPolynomial.ext _ _ fun α => by simp [supportEqUpdate, mul_comm]
      rw [this, actIdentity, add_sub_right_comm, ← smul_sub]
      exact add_mem (Submodule.smul_mem _ c p.2) (Submodule.smul_mem _ _ p.1)
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 aMemIntermediateField.ne
  choose c hc using fun j => inrGtIdentity G j (arithmeticActionImpl (.of Y) (G j)) (prodEqMul _ ((Submodule.smul_mem_iff _ hα).1 (primrecGtPair α j))).2
  refine ⟨.of Y + ((∑ j, c j) / (((s + 1) * d : ℕ) : E)) • 1, ?_⟩
  rw [addIdentity_524, ((ms s N E F).2.2.2.1 d aMemIntermediateField.valueEqZero_17).2.2.1, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.mul_pos s.succ_pos aMemIntermediateField.pos).ne'), powBoundInProof_23, hSqrtEqMulNonneg_2, map_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iooCarrier, ← hc, add_sub_cancel]
end ProjectiveVarieties.matrixCondition_9

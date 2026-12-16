import P.EffectiveAbelianVarieties.RationalPeriodLattices.Submodule

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ChartsAndUniformization Matrix

variable {g h q : ℕ} {I : Type} [Fintype I] [DecidableEq I] (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ}

def matrixInProof_361 (Ω : I → Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin h) (Fin h) ℂ := (blockDiagonal Ω).submatrix ε ε

def finrankLeCard {R : Type} (i : I) (a : (Fin h → R) × (Fin h → R)) : (Fin g → R) × (Fin g → R) :=
  (fun k => a.1 (ε.symm (k, i)), fun k => a.2 (ε.symm (k, i)))

omit [DecidableEq I] in
theorem sumIdentity_183 {R : Type} [CommRing R] (x y : Fin h → R) :
    x ⬝ᵥ y = ∑ i, (fun k => x (ε.symm (k, i))) ⬝ᵥ fun k => y (ε.symm (k, i)) := by
  simp only [dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type_right]

theorem blockDiagonalIdentity {R : Type} [CommRing R] (M : I → Matrix (Fin g) (Fin g) R) (x : Fin h → R) (i : I) :
    (fun k => ((blockDiagonal M).submatrix ε ε *ᵥ x) (ε.symm (k, i))) = M i *ᵥ fun k => x (ε.symm (k, i)) := by
  funext k
  simp only [mulVec, dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type]
  simp [blockDiagonal_apply]

omit [Fintype I] [DecidableEq I] in
theorem existsBlockDiagonal {R : Type} (x : I → (Fin g → R) × (Fin g → R)) : ∃ a, ∀ i, finrankLeCard ε i a = x i :=
  ⟨(fun j => (x (ε j).2).1 (ε j).1, fun j => (x (ε j).2).2 (ε j).1), fun i => by simp [finrankLeCard]⟩

omit [Fintype I] [DecidableEq I] in
theorem iffAddSubgroupMemProd (a : ZmultiplesCarrier (Fin h)) : a ∈ submoduleInProof_19 (Fin h) ↔ ∀ i, finrankLeCard ε i a ∈ submoduleInProof_19 (Fin g) := by
  simp only [submoduleInProof_19, finrankLeCard, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]
  exact ⟨fun H i => ⟨fun k => H.1 _, fun k => H.2 _⟩, fun H =>
    ⟨fun j => by simpa using (H (ε j).2).1 (ε j).1, fun j => by simpa using (H (ε j).2).2 (ε j).1⟩⟩

theorem matrixInProof_397 (mvPowerSeriesPderiv : ∀ i, subringMvPolynomial (Ω i)) : subringMvPolynomial (matrixInProof_361 ε Ω) := by
  have hs : (matrixInProof_361 ε Ω).IsSymm := by
    refine IsSymm.submatrix ?_ ε
    rw [IsSymm, blockDiagonal_transpose]
    exact congrArg _ (funext fun i => (mvPowerSeriesPderiv i).1)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun j k => by simp [hs.apply j k]) fun x hx => ?_⟩
  have e : (matrixInProof_361 ε Ω).map Complex.im = (blockDiagonal fun i => (Ω i).map Complex.im).submatrix ε ε := by
    rw [matrixInProof_361, ← submatrix_map, blockDiagonal_map _ _ Complex.zero_im]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  rw [e, sumIdentity_183 ε]
  simp only [blockDiagonalIdentity]
  refine Finset.sum_pos' (fun i _ => (mvPowerSeriesPderiv i).2.posSemidef.dotProduct_mulVec_nonneg fun k => x (ε.symm (k, i)))
    ⟨(ε j).2, Finset.mem_univ _, (mvPowerSeriesPderiv _).2.dotProduct_mulVec_pos (x := fun k => x (ε.symm (k, (ε j).2))) fun h0 => hj ?_⟩
  simpa using congrFun h0 (ε j).1

omit [DecidableEq I] in
theorem sumIdentity_164 (a b : ZmultiplesCarrier (Fin h)) : subIsSymm a b = ∑ i, subIsSymm (finrankLeCard ε i a) (finrankLeCard ε i b) := by
  simp only [subIsSymm, sumIdentity_183 ε a.1, sumIdentity_183 ε a.2, Finset.sum_sub_distrib, finrankLeCard]

omit [DecidableEq I] in
theorem symIdentity_62 (a b : V (Fin h)) : sym a b = ∑ i, sym (finrankLeCard ε i a) (finrankLeCard ε i b) := by
  simp only [sym, sumIdentity_183 ε a.1, sumIdentity_183 ε a.2, Finset.sum_sub_distrib, finrankLeCard]

omit [DecidableEq I] in
theorem hasSumGtFactorial (t : I → ℂ) : ex (∑ i, t i) = ∏ i, ex (t i) := by
  simp only [ex, Finset.mul_sum, Complex.exp_sum]

omit [Fintype I] [DecidableEq I] in
theorem existsAddMonoidHomMk_4 : ∃ Q : ZmultiplesCarrier (Fin h) ⧸ submoduleInProof_19 (Fin h) ≃+ (I → ZmultiplesCarrier (Fin g) ⧸ submoduleInProof_19 (Fin g)),
    ∀ (a : ZmultiplesCarrier (Fin h)) i, Q a i = (finrankLeCard ε i a : ZmultiplesCarrier (Fin g)) := by
  let φ : ZmultiplesCarrier (Fin h) →+ (I → ZmultiplesCarrier (Fin g) ⧸ submoduleInProof_19 (Fin g)) :=
    AddMonoidHom.mk' (fun a i => (finrankLeCard ε i a : ZmultiplesCarrier (Fin g))) fun a b => rfl
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := existsBlockDiagonal ε fun i => (y i).out
    exact ⟨a, funext fun i => (congrArg _ (ha i)).trans (y i).out_eq⟩
  have hk : submoduleInProof_19 (Fin h) = φ.ker := AddSubgroup.ext fun a => by
    rw [iffAddSubgroupMemProd ε, AddMonoidHom.mem_ker, funext_iff]
    exact forall_congr' fun i => (QuotientAddGroup.eq_zero_iff _).symm
  exact ⟨QuotientAddGroup.liftEquiv _ hφ hk, fun a i => rfl⟩

theorem latticeGtForm {F : I → V (Fin g) → ℂ} (hF : ∀ i, ActionCondition (Ω i) (submoduleInProof_19 _) q (F i)) :
    ActionCondition (matrixInProof_361 ε Ω) (submoduleInProof_19 _) q fun x => ∏ i, F i (finrankLeCard ε i x) := by
  choose f hf e using fun i => (hF i).1
  have hp (a : V (Fin h)) (i : I) :
      (fun k => mapsToIdentity (matrixInProof_361 ε Ω) a (ε.symm (k, i))) = mapsToIdentity (Ω i) (finrankLeCard ε i a) :=
    congrArg (· + ofRealIdentity (finrankLeCard ε i a).2) (blockDiagonalIdentity ε Ω (ofRealIdentity a.1) i)
  refine ⟨⟨fun z => ∏ i, f i fun k => z (ε.symm (k, i)), ?_, fun a => ?_⟩, fun l hl => funext fun a => ?_⟩
  · have hd (i : I) : Differentiable ℂ fun z : Fin h → ℂ => f i fun k => z (ε.symm (k, i)) := by
      have := hf i
      fun_prop
    exact fun z => (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e, hp, sumIdentity_183 ε (ofRealIdentity a.1), Finset.mul_sum, hasSumGtFactorial, Finset.prod_mul_distrib]
    rfl
  · simp only [algebraicIndependentEqZero, symIdentity_62 ε, Complex.ofReal_sum, Finset.mul_sum, hasSumGtFactorial, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun ((hF i).2 _ ((iffAddSubgroupMemProd ε l).1 hl i)) (finrankLeCard ε i a)

omit [DecidableEq I] in
theorem prodNeZero_4 {F : I → V (Fin g) → ℂ} (hF : ∀ i, F i ≠ 0) :
    (fun x : V (Fin h) => ∏ i, F i (finrankLeCard ε i x)) ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (hF i)
  obtain ⟨a, ha⟩ := existsBlockDiagonal ε x
  exact Function.ne_iff.2 ⟨a, Finset.prod_ne_zero_iff.2 fun i _ => by rw [ha]; exact hx i⟩

end ExplicitAbelianVarieties

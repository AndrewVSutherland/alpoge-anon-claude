module
public import P.FaltingsHeightBounds.GaussValuationExtensions.Isomorphic

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

section Matching

open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] {A : AbelianVariety K} {σ : K →+* ℂ} {L : Type} [Field L]
  {i : L →+* ℂ} {τ : Matrix (Fin A.dim) (Fin A.dim) ℂ} [(idealMvPolynomial_3 L i τ M).IsPrime]
  {ψ : (Fin A.dim → ℂ) → A.points σ}

variable (M A i τ ψ) in
def DimIsOpenCondition (f : A.functionField) (x : FractionRingMvPolynomialCarrier_4 M L i τ) : Prop :=
  ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
    ∃ h : (Fin A.dim → ℂ) → ℂ, A.ToOverOpensCondition ψ f h V ∧ MvPolynomialMvPolynomialCondition_10 M i τ x h V

variable {f f' : A.functionField} {x x' : FractionRingMvPolynomialCarrier_4 M L i τ}

theorem DimIsOpenCondition.eq (hLogBound_36 : MatrixSiegelCondition_22) (hτ : SiegelImpl τ)
    (hx : DimIsOpenCondition M A i τ ψ f x) (hx' : DimIsOpenCondition M A i τ ψ f x') : x = x' := by
  obtain ⟨V, -, hV, hNeInProof, h, hf, hc⟩ := hx Set.univ isOpen_univ Set.univ_nonempty
  obtain ⟨V', hVBound, hV', hne', h', hf', hc'⟩ := hx' V hV hNeInProof
  exact ((hc.mono hVBound).congr ((hf.mono A ψ hVBound).isomorphicImpl A ψ hf')).eq hLogBound_36 hτ hV' hne' hc'

theorem DimIsOpenCondition.add (hx : DimIsOpenCondition M A i τ ψ f x) (hx' : DimIsOpenCondition M A i τ ψ f' x') :
    DimIsOpenCondition M A i τ ψ (f + f') (x + x') := by
  intro V₀ locInl hneInProof
  obtain ⟨V, hToOver, hV, hNeInProof, h, hf, hc⟩ := hx V₀ locInl hneInProof
  obtain ⟨V', hVBound, hV', hne', h', hf', hc'⟩ := hx' V hV hNeInProof
  exact ⟨V', hVBound.trans hToOver, hV', hne', h + h', (hf.mono A ψ hVBound).add A ψ hf',
    (hc.mono hVBound).add hne' hc'⟩

theorem DimIsOpenCondition.mul (hx : DimIsOpenCondition M A i τ ψ f x) (hx' : DimIsOpenCondition M A i τ ψ f' x') :
    DimIsOpenCondition M A i τ ψ (f * f') (x * x') := by
  intro V₀ locInl hneInProof
  obtain ⟨V, hToOver, hV, hNeInProof, h, hf, hc⟩ := hx V₀ locInl hneInProof
  obtain ⟨V', hVBound, hV', hne', h', hf', hc'⟩ := hx' V hV hNeInProof
  exact ⟨V', hVBound.trans hToOver, hV', hne', h * h', (hf.mono A ψ hVBound).mul A ψ hf',
    (hc.mono hVBound).mul hc'⟩

theorem algebraMapFunctionField [Algebra K L] (algebraMapInProof_181 : i.comp (algebraMap K L) = σ) (k : K) :
    DimIsOpenCondition M A i τ ψ (algebraMap K A.functionField k) (algebraMap L _ (algebraMap K L k)) :=
  fun V₀ locInl hneInProof => ⟨V₀, subset_rfl, locInl, hneInProof, fun _ => σ k, A.algebraMapGt_5 ψ k V₀,
    (algebraMapGt_13 M i τ (algebraMap K L k) V₀).congr fun z _ => by rw [← algebraMapInProof_181]; rfl⟩

theorem DimIsOpenCondition.polynomialNeNum : ∀ (m : ℕ) (f : Fin m → A.functionField)
    (x : Fin m → FractionRingMvPolynomialCarrier_4 M L i τ), (∀ k, DimIsOpenCondition M A i τ ψ (f k) (x k)) →
    ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
      ∃ h : Fin m → (Fin A.dim → ℂ) → ℂ,
        ∀ k, A.ToOverOpensCondition ψ (f k) (h k) V ∧ MvPolynomialMvPolynomialCondition_10 M i τ (x k) (h k) V := by
  intro m
  induction m with
  | zero =>
    intro f x _ V₀ locInl hneInProof
    exact ⟨V₀, subset_rfl, locInl, hneInProof, fun _ _ => 0, fun k => k.elim0⟩
  | succ m ih =>
    intro f x hx V₀ locInl hneInProof
    obtain ⟨V, hToOver, hV, hNeInProof, h, hh⟩ :=
      ih (fun k => f k.castSucc) (fun k => x k.castSucc) (fun k => hx _) V₀ locInl hneInProof
    obtain ⟨V', hVBound, hV', hne', h', hf', hc'⟩ := hx (Fin.last m) V hV hNeInProof
    refine ⟨V', hVBound.trans hToOver, hV', hne', Fin.lastCases h' h, fun k => ?_⟩
    induction k using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using ⟨hf', hc'⟩
    | cast k =>
      simpa only [Fin.lastCases_castSucc] using ⟨(hh k).1.mono A ψ hVBound, (hh k).2.mono hVBound⟩

variable (M A i τ ψ) in
def FunctionFieldDimCondition (x : FractionRingMvPolynomialCarrier_4 M L i τ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.functionField),
    ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
      ∃ h : Fin n → (Fin A.dim → ℂ) → ℂ, (∀ k, A.ToOverOpensCondition ψ (f k) (h k) V) ∧
        MvPolynomialMvPolynomialCondition_10 M i τ x (fun z => ∑ k, i (a k) * h k z) V

theorem algebraMapInProof_114 (ℓ : L) : FunctionFieldDimCondition M A i τ ψ (algebraMap L _ ℓ) :=
  ⟨1, fun _ => ℓ, fun _ => 1, fun V₀ locInl hneInProof => ⟨V₀, subset_rfl, locInl, hneInProof, fun _ _ => 1,
    fun _ => by simpa using A.algebraMapGt_5 ψ (1 : K) V₀,
    (algebraMapGt_13 M i τ ℓ V₀).congr fun z _ => by simp⟩⟩

theorem FunctionFieldDimCondition.add (hx : FunctionFieldDimCondition M A i τ ψ x) (hx' : FunctionFieldDimCondition M A i τ ψ x') :
    FunctionFieldDimCondition M A i τ ψ (x + x') := by
  obtain ⟨n, a, f, hf⟩ := hx
  obtain ⟨m, a', f', hf'⟩ := hx'
  refine ⟨n + m, Fin.append a a', Fin.append f f', fun V₀ locInl hneInProof => ?_⟩
  obtain ⟨V, hToOver, hV, hNeInProof, h, hh, hc⟩ := hf V₀ locInl hneInProof
  obtain ⟨V', hVBound, hV', hne', h', hh', hc'⟩ := hf' V hV hNeInProof
  refine ⟨V', hVBound.trans hToOver, hV', hne', Fin.append h h', fun k => ?_, ?_⟩
  · induction k using Fin.addCases with
    | left k => simpa using (hh k).mono A ψ hVBound
    | right k => simpa using hh' k
  · refine ((hc.mono hVBound).add hne' hc').congr fun z _ => ?_
    simp [Fin.sum_univ_add]

theorem FunctionFieldDimCondition.mul (hx : FunctionFieldDimCondition M A i τ ψ x) (hx' : FunctionFieldDimCondition M A i τ ψ x') :
    FunctionFieldDimCondition M A i τ ψ (x * x') := by
  obtain ⟨n, a, f, hf⟩ := hx
  obtain ⟨m, a', f', hf'⟩ := hx'
  let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
  refine ⟨n * m, fun q => a (e.symm q).1 * a' (e.symm q).2,
    fun q => f (e.symm q).1 * f' (e.symm q).2, fun V₀ locInl hneInProof => ?_⟩
  obtain ⟨V, hToOver, hV, hNeInProof, h, hh, hc⟩ := hf V₀ locInl hneInProof
  obtain ⟨V', hVBound, hV', hne', h', hh', hc'⟩ := hf' V hV hNeInProof
  refine ⟨V', hVBound.trans hToOver, hV', hne', fun q z => h (e.symm q).1 z * h' (e.symm q).2 z,
    fun q => ((hh _).mono A ψ hVBound).mul A ψ (hh' _), ?_⟩
  refine ((hc.mono hVBound).mul hc').congr fun z _ => ?_
  show (∑ k, i (a k) * h k z) * (∑ l, i (a' l) * h' l z) =
    ∑ q, i (a (e.symm q).1 * a' (e.symm q).2) * (h (e.symm q).1 z * h' (e.symm q).2 z)
  rw [show (∑ q, i (a (e.symm q).1 * a' (e.symm q).2) * (h (e.symm q).1 z * h' (e.symm q).2 z)) =
      ∑ p : Fin n × Fin m, i (a p.1 * a' p.2) * (h p.1 z * h' p.2 z) from
    e.symm.sum_comp (fun p : Fin n × Fin m => i (a p.1 * a' p.2) * (h p.1 z * h' p.2 z)),
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring

theorem aevalInProof_24 {r : CharZeroDerivationRankGermData A.dim M → FractionRingMvPolynomialCarrier_4 M L i τ}
    (hr : ∀ c, FunctionFieldDimCondition M A i τ ψ (r c)) (P : MvPolynomial (CharZeroDerivationRankGermData A.dim M) L) :
    FunctionFieldDimCondition M A i τ ψ (aeval r P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using algebraMapInProof_114 (M := M) (A := A) (i := i) (τ := τ) (ψ := ψ) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p c hp => simpa using hp.mul (hr c)

omit [(idealMvPolynomial_3 L i τ M).IsPrime] in
theorem isOpenNeZero (hLogBound_36 : MatrixSiegelCondition_22) (hτ : SiegelImpl τ)
    {Q : MvPolynomial (CharZeroDerivationRankGermData A.dim M) L} (hQ : Q ∉ idealMvPolynomial_3 L i τ M)
    {V₀ : Set (Fin A.dim → ℂ)} (locInl : IsOpen V₀) (hneInProof : V₀.Nonempty) :
    ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ ∀ z ∈ V, evalInProof_14 i τ M Q z ≠ 0 := by
  have hcont : Continuous (evalInProof_14 i τ M Q) :=
    (differentiableGtEval_2 (fun c z => expInProof_2 M τ z c)
      (fun c => ExistsPartitionApproximatesLinearTheory.differentiableGt hτ.2 c) (map i Q)).continuous
  refine ⟨V₀ ∩ {z | evalInProof_14 i τ M Q z ≠ 0}, Set.inter_subset_left,
    locInl.inter (isOpen_ne_fun hcont continuous_const), ?_, fun z hz => hz.2⟩
  by_contra hcon
  apply hQ
  refine pMembership_20 hLogBound_36 i hτ Q locInl hneInProof fun z hz => ?_
  by_contra hz'
  exact hcon ⟨z, hz, hz'⟩

theorem mvPolynomialInProof_543 (hLogBound_36 : MatrixSiegelCondition_22) (hτ : SiegelImpl τ) (hM : 0 < M)
    (mvPolynomialInProof_1019 : X (arithmeticAbelianHeights_5 hM) ∉ idealMvPolynomial_3 L i τ M) {c : CharZeroDerivationRankGermData A.dim M}
    (hfam : ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.functionField),
      ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
        ∃ (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧
          V.Nonempty ∧ (∀ k, A.ToOverOpensCondition ψ (f k) (h k) V) ∧
          ∀ z ∈ V, expInProof_59 hM τ c z = ∑ k, i (a k) * h k z) :
    FunctionFieldDimCondition M A i τ ψ
      (mvPolynomialInProof_419 M L i τ (X c) / mvPolynomialInProof_419 M L i τ (X (arithmeticAbelianHeights_5 hM))) := by
  obtain ⟨n, a, f, hfam⟩ := hfam
  refine ⟨n, a, f, fun V₀ locInl hneInProof => ?_⟩
  obtain ⟨W, hHne_4, hW, hHne_2, hPolynomialGtAlgebraMap⟩ := isOpenNeZero (A := A) hLogBound_36 hτ mvPolynomialInProof_1019 locInl hneInProof
  obtain ⟨h, V, hVW, hV, hNeInProof, hf, hrel⟩ := hfam W hW hHne_2
  refine ⟨V, hVW.trans hHne_4, hV, hNeInProof, h, hf, X c, X (arithmeticAbelianHeights_5 hM), rfl,
    fun z hz => ⟨hPolynomialGtAlgebraMap z (hVW hz), ?_⟩⟩
  show ∑ k, i (a k) * h k z = _
  rw [← hrel z hz]
  simp [expInProof_59]

variable (M A i τ ψ) in
def FunctionFieldDimCondition_2 {m : ℕ} (x : Fin m → FractionRingMvPolynomialCarrier_4 M L i τ) : Prop :=
  ∃ (n : ℕ) (a : Fin m → Fin n → L) (f : Fin n → A.functionField),
    ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
      ∃ h : Fin n → (Fin A.dim → ℂ) → ℂ, (∀ k, A.ToOverOpensCondition ψ (f k) (h k) V) ∧
        ∀ j, MvPolynomialMvPolynomialCondition_10 M i τ (x j) (fun z => ∑ k, i (a j k) * h k z) V

theorem subsetRflSuccMap : ∀ (m : ℕ) (x : Fin m → FractionRingMvPolynomialCarrier_4 M L i τ),
    (∀ j, FunctionFieldDimCondition M A i τ ψ (x j)) → FunctionFieldDimCondition_2 M A i τ ψ x := by
  intro m
  induction m with
  | zero =>
    intro x _
    exact ⟨0, fun j => j.elim0, Fin.elim0, fun V₀ locInl hneInProof =>
      ⟨V₀, subset_rfl, locInl, hneInProof, Fin.elim0, fun k => k.elim0, fun j => j.elim0⟩⟩
  | succ m ih =>
    intro x hx
    obtain ⟨n, a, f, hf⟩ := ih (fun j => x j.castSucc) (fun j => hx _)
    obtain ⟨n', a', f', hf'⟩ := hx (Fin.last m)
    refine ⟨n + n', Fin.lastCases (Fin.append 0 a') (fun j => Fin.append (a j) 0),
      Fin.append f f', fun V₀ locInl hneInProof => ?_⟩
    obtain ⟨V, hToOver, hV, hNeInProof, h, hh, hc⟩ := hf V₀ locInl hneInProof
    obtain ⟨V', hVBound, hV', hne', h', hh', hc'⟩ := hf' V hV hNeInProof
    refine ⟨V', hVBound.trans hToOver, hV', hne', Fin.append h h', fun k => ?_, fun j => ?_⟩
    · induction k using Fin.addCases with
      | left k => simpa using (hh k).mono A ψ hVBound
      | right k => simpa using hh' k
    · induction j using Fin.lastCases with
      | last => exact hc'.congr fun z _ => by simp [Fin.sum_univ_add]
      | cast j => exact ((hc j).mono hVBound).congr fun z _ => by simp [Fin.sum_univ_add]

end Matching

theorem powEqAeval_6 {ι R F : Type} [Field R] [Field F] [Algebra R F]
    (ρ : MvPolynomial ι R →ₐ[R] F) {c₀ : ι} (h₀ : ρ (X c₀) ≠ 0) {P : MvPolynomial ι R} {e : ℕ}
    (hP : P.IsHomogeneous e) : ρ P / ρ (X c₀) ^ e = aeval (fun c => ρ (X c) / ρ (X c₀)) P := by
  have hρ : ρ P = aeval (fun c => ρ (X c)) P := by
    conv_lhs => rw [MvPolynomial.aeval_unique ρ]
    rfl
  rw [hρ, aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ k ∈ d.support, d k = e := by
    have := hP (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [mul_div_assoc]
  congr 1
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]

theorem existsMvPolynomialLetI {ι L : Type} [Field L] (i : L →+* ℂ) (P Q : MvPolynomial ι ℂ) {e : ℕ}
    (hP : P.IsHomogeneous e) (hQ : Q.IsHomogeneous e) :
    ∃ (m : ℕ) (w : Fin m → ℂ) (diagonalFMembership diagonalFMembershipMvPolynomial : Fin m → MvPolynomial ι L),
      (letI := i.toAlgebra; LinearIndependent L w) ∧ (∀ j, (diagonalFMembership j).IsHomogeneous e) ∧
      (∀ j, (diagonalFMembershipMvPolynomial j).IsHomogeneous e) ∧ (∀ x : ι → ℂ, eval x P = ∑ j, w j * eval x (map i (diagonalFMembership j))) ∧
      ∀ x : ι → ℂ, eval x Q = ∑ j, w j * eval x (map i (diagonalFMembershipMvPolynomial j)) := by
  letI := i.toAlgebra
  classical
  let S : Finset ℂ := P.support.image (fun s => P.coeff s) ∪
    Q.support.image (fun s => Q.coeff s)
  let W := Submodule.span L (S : Set ℂ)
  let logMax_2 := Module.finBasis L W
  let cf : ℂ → Fin (Module.finrank L W) → L := fun γ j => if hγ : γ ∈ W then logMax_2.repr ⟨γ, hγ⟩ j else 0
  have hcf : ∀ γ ∈ W, γ = ∑ j, i (cf γ j) * (logMax_2 j : ℂ) := by
    intro γ hγ
    have := congrArg Subtype.val (logMax_2.sum_repr ⟨γ, hγ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def,
      RingHom.algebraMap_toAlgebra] at this
    simp only [cf, dif_pos hγ]
    exact this.symm
  let mk : MvPolynomial ι ℂ → Fin (Module.finrank L W) → MvPolynomial ι L :=
    fun R j => ∑ s ∈ R.support, monomial s (cf (R.coeff s) j)
  have hmkImpl : ∀ R : MvPolynomial ι ℂ, R.IsHomogeneous e → ∀ j, (mk R j).IsHomogeneous e := by
    intro R hR j
    refine IsHomogeneous.sum _ _ _ fun s hs => ?_
    refine isHomogeneous_monomial _ ?_
    have := hR (mem_support_iff.1 hs)
    have h2 : ∑ k ∈ s.support, s k = e := by simpa [Finsupp.weight_apply, Finsupp.sum] using this
    exact h2
  have logHeightLeFinrank : ∀ R : MvPolynomial ι ℂ, (∀ s ∈ R.support, R.coeff s ∈ W) →
      ∀ x : ι → ℂ, eval x R = ∑ j, (logMax_2 j : ℂ) * eval x (map i (mk R j)) := by
    intro R hR x
    simp only [mk, map_sum, map_monomial, eval_monomial, Finset.mul_sum]
    rw [Finset.sum_comm, eval_eq]
    refine Finset.sum_congr rfl fun s hs => ?_
    nth_rewrite 1 [hcf _ (hR s hs)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finsupp.prod]
    ring
  refine ⟨_, fun j => logMax_2 j, mk P, mk Q,
    logMax_2.linearIndependent.map' W.subtype (Submodule.ker_subtype W), hmkImpl P hP, hmkImpl Q hQ,
    logHeightLeFinrank P fun s hs => Submodule.subset_span ?_, logHeightLeFinrank Q fun s hs => Submodule.subset_span ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)

theorem reprEqSum {K L : Type} [Field K] [Field L] [Algebra K L] {d : ℕ}
    (bbImpl : Module.Basis (Fin d) K L) (σ : K →+* ℂ) (i : L →+* ℂ)
    (algebraMapInProof_181 : i.comp (algebraMap K L) = σ) {n : ℕ} (a : Fin n → L) (H : Fin n → ℂ) :
    ∑ l, i (bbImpl l) * ∑ k, σ (bbImpl.repr (a k) l) * H k = ∑ k, i (a k) * H k := by
  have hig : ∀ k, i (a k) = ∑ l, σ (bbImpl.repr (a k) l) * i (bbImpl l) := by
    intro k
    conv_lhs => rw [← bbImpl.sum_repr (a k)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, ← algebraMapInProof_181]
    rfl
  simp only [hig, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem linearIndependentInProof_10 {R N ι : Type} [Ring R] [AddCommGroup N]
    {_m : Module R N} [Fintype ι] {v : ι → N}
    (h : ∀ g : ι → R, ∑ k, g k • v k = 0 → ∀ k, g k = 0) : LinearIndependent R v :=
  (Fintype.linearIndependent_iff (R := R) (v := v)).2 h


end Arithmetic.AbelianHeights

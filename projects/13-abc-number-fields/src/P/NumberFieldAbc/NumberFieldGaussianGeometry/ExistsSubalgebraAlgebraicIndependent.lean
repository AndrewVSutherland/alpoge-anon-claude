import P.NumberFieldAbc.NumberFieldGaussianGeometry.NumberFieldBasisFinrankActData
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.FlatMap

section

open scoped ENNReal
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework SubmoduleSystem

section flatInProof_17
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}

omit [Fintype n] in
theorem matrixIdentity_281 (t : Matrix κ ι R) : matrixInProof_109 n t = matrixInProof_307 n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [matrixInProof_109, matrixInProof_307, h]
  · simp [matrixInProof_109, matrixInProof_307, h, Ne.symm h]

omit [Fintype n] in
theorem matrixIdentity_724 (t : Matrix κ ι R) :
    matrixInProof_307 n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [matrixInProof_307, Matrix.kroneckerMap_apply]
  · simp [matrixInProof_307, Matrix.kroneckerMap_apply, h, Ne.symm h]

theorem matrixIdentity_793 [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    matrixInProof_307 n (s * t) = matrixInProof_307 n s * matrixInProof_307 n t := by
  rw [matrixIdentity_724, matrixIdentity_724, matrixIdentity_724, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]

omit [Fintype n] in
theorem matrixEqOne_81 [DecidableEq ι] : matrixInProof_307 n (1 : Matrix ι ι R) = 1 := by
  rw [matrixIdentity_724, Matrix.one_kronecker_one]

theorem matrixEqOne_47 [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R}
    (h : s * t = 1) :
    matrixInProof_307 n s * matrixInProof_307 n t = 1 := by
  rw [← matrixIdentity_793, h, matrixEqOne_81]
end flatInProof_17

section Flat
variable {R : Type} [CommRing R] {M : SubmoduleSystem R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι]
  [Fintype κ]

def subInProof_106 (n : Type) [Fintype n] (U : M.Sub Unit) : (M.existsSubalgebraAlgebraicIndependent n).Sub Unit :=
  flat.symm (U.pow (Unit × n))

theorem flatIdentity_9 (U : M.Sub Unit) : flat ((subInProof_106 n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => flatIffElim.trans <|
      (Sub.aevalMemSubmodule_3 (M := M.existsSubalgebraAlgebraicIndependent n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (flatIff (B := U.pow (Unit × n))).trans Sub.aevalMemSubmodule_3).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩
      Sub.aevalMemSubmodule_3.symm

theorem flatIdentity_4 (A : (M.existsSubalgebraAlgebraicIndependent n).Sub ι) (B : (M.existsSubalgebraAlgebraicIndependent n).Sub κ) :
    flat (A.directSum B) = ((flat A).directSum (flat B)).comap
        (selImpl R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => flatIffElim.trans <|
      (Sub.directSumSubmodulesIffInl (M := M.existsSubalgebraAlgebraicIndependent n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.comapSubmoduleIff_2.trans Sub.directSumSubmodulesIffInl)

omit [Fintype ι] in
theorem selEqOne [DecidableEq ι] (e : κ ≃ ι) : selImpl R e.symm * selImpl R e = 1 := by
  rw [selIdentity, e.self_comp_symm, oneIdentity_6]
end Flat

end Arithmetic.AllDegreesForm

end

section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework SubmoduleSystem

section UltrafilterTendstoAtTopRepData
variable {n : Type} [Fintype n] [Nonempty n]

theorem cardNeZero_12 : (Fintype.card n : ℝ≥0∞) ≠ 0 := by
  simp [Fintype.card_ne_zero]

omit [Nonempty n] in
theorem cardDistinct_3 : (Fintype.card n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _

omit [Nonempty n] in
theorem cardIff_4 {a : ℝ≥0∞} : a / Fintype.card n = 0 ↔ a = 0 := by
  simp [ENNReal.div_eq_zero_iff]

theorem cardIff_5 {a : ℝ≥0∞} : a / Fintype.card n ≠ ∞ ↔ a ≠ ∞ := by
  simp [ENNReal.div_eq_top, cardNeZero_12 (n := n)]

theorem cardEqA_2 (a : ℝ≥0∞) : (Fintype.card n : ℝ≥0∞) * (a / Fintype.card n) = a :=
  ENNReal.mul_div_cancel cardNeZero_12 cardDistinct_3

theorem tendstoIff {α : Type} {l : Filter α} {f : α → ℝ≥0∞} :
    Tendsto (fun x => f x / Fintype.card n) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    simpa [cardEqA_2] using ENNReal.Tendsto.const_mul h
        (Or.inr (cardDistinct_3 (n := n)))
  · intro h
    simpa using ENNReal.Tendsto.div_const h (Or.inr (cardNeZero_12 (n := n)))
end UltrafilterTendstoAtTopRepData

section CompleteMeasuredSubmoduleSystem
variable (N : CompleteMeasuredSubmoduleSystem.{0} ℤ) (n : Type) [Fintype n] [Nonempty n]

def relFlat {ι : Type} [Fintype ι] (A B : (N.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) : ℝ≥0∞ :=
  N.rel (flat A) (flat B) / Fintype.card n

omit [Nonempty n] in
theorem relFlat_2 : SubmoduleSystemRelSubRelMapData_2 (N.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n) (relFlat N n) where
  relEqZero h := by rw [relFlat, N.rel_eq_zero_of_le (flat.monotone h), ENNReal.zero_div]
  hRelIdentity A B := by rw [relFlat, relFlat, OrderIso.map_inf, N.rel_inf]
  rel_add h h' := by
    rw [relFlat, relFlat, relFlat, N.rel_add (flat.monotone h) (flat.monotone h'),
        ENNReal.add_div]
  rel_map t A B := by rw [relFlat, relFlat, OrderIso.map_sup, flat_map, flatIdentity_2, N.rel_map]

def StrictSubRelRelMapData.existsSubalgebraAlgebraicIndependent : CompleteMeasuredSubmoduleSystem.{0} ℤ where
  toMeasuredSubmoduleSystem := MeasuredSubmoduleSystem.subringLinearMap (N.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n) (relFlat N n) (relFlat_2 N n)
  strict h := flat.le_iff_le.1 (N.strict (cardIff_4.1 h))
  complete :=
    { up := fun A mono fin => by
        have powLeAck : (⨆ k, N.rel (flat (A k)) (flat (A 0))) ≠ ∞ :=
          (cardIff_5 (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.up (fun k => flat (A k)) (flat.monotone.comp mono) powLeAck
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (flat.symm B)) (flat (A k)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendstoIff.2 hB
      down := fun A anti fin => by
        have powLeAck : (⨆ k, N.rel (flat (A 0)) (flat (A k))) ≠ ∞ :=
          (cardIff_5 (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.down (fun k => flat (A k))
            (flat.monotone.comp_antitone anti) powLeAck
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (A k)) (flat (flat.symm B)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendstoIff.2 hB }

end CompleteMeasuredSubmoduleSystem

section Equiv
variable (N : LatticeSystem.{0} ℤ) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem SubSublatticeFinMapMemData.comapSubmoduleMembership_2 (e : κ ≃ ι) {X : N.toSubmoduleSystem.Sub κ} (hX : X ∈ N.L κ) :
    X.comap (selImpl ℤ e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (selEqOne e)).2 X hX

theorem SubSublatticeFinMapMemData.shiftIdentity_23 (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, SubSublatticeFinMapMemData.comapSubmoduleMembership_2 N e X.2⟩).1 =
        (N.shift s κ X).1.comap (selImpl ℤ e) := by
  classical
  exact (N.shift_map_and_comap s _ _ (selEqOne e) X).2

theorem SubSublatticeFinMapMemData.shiftIdentity_4 (s : ℝ) {X Y : N.toSubmoduleSystem.Sub ι} (h : X = Y) (hX : X ∈ N.L ι)
    (hY : Y ∈ N.L ι) :
    (N.shift s ι ⟨X, hX⟩).1 = (N.shift s ι ⟨Y, hY⟩).1 := by
  subst h; rfl
end Equiv

section LatticeSystem
variable (N : LatticeSystem.{0} ℤ) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

def sublatticeSub_5 (ι : Type) [Fintype ι] : Sublattice ((N.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) where
  carrier := {A | flat A ∈ N.L (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (N.L _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (N.L _).infClosed hA hB

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubIffFlat {ι : Type} [Fintype ι] {A : (N.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι} :
    A ∈ sublatticeSub_5 N n ι ↔ flat A ∈ N.L (ι × n) := Iff.rfl

def sublatticeSub_11 (ι : Type) [Fintype ι] : sublatticeSub_5 N n ι ≃o N.L (ι × n) where
  toFun A := ⟨flat A.1, A.2⟩
  invFun B := ⟨flat.symm B.1, by
    show flat (flat.symm B.1) ∈ N.L (ι × n)
    rw [OrderIso.apply_symm_apply]
    exact B.2⟩
  left_inv A := Subtype.ext (flat.symm_apply_apply A.1)
  right_inv B := Subtype.ext (flat.apply_symm_apply B.1)
  map_rel_iff' := flat.le_iff_le

def sublatticeSub_7 (s : ℝ) (ι : Type) [Fintype ι] : sublatticeSub_5 N n ι ≃o sublatticeSub_5 N n ι :=
  (sublatticeSub_11 N n ι).trans ((N.shift s (ι × n)).trans (sublatticeSub_11 N n ι).symm)

variable {N n}

omit [DecidableEq n] [Nonempty n] in
theorem flatEqShift (s : ℝ) {ι : Type} [Fintype ι] (A : sublatticeSub_5 N n ι) :
    flat (sublatticeSub_7 N n s ι A).1 = (N.shift s (ι × n) ⟨flat A.1, A.2⟩).1 :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubEqShift (s : ℝ) {ι : Type} [Fintype ι] (A : sublatticeSub_5 N n ι) :
    sublatticeSub_11 N n ι (sublatticeSub_7 N n s ι A) = N.shift s (ι × n) (sublatticeSub_11 N n ι A) :=
  (sublatticeSub_11 N n ι).apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem flatIdentity_8 (ι : Type) [Fintype ι] : flat ((subInProof_106 n N.o).pow ι) = N.o.pow (ι × n) :=
  flatIdentity_9 N.o

variable (N n) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubMembership_3 (ι : Type) [Fintype ι] : (subInProof_106 n N.o).pow ι ∈ sublatticeSub_5 N n ι := by
  rw [sublatticeSubIffFlat, flatIdentity_8]
  exact N.pow_mem _

omit [DecidableEq n] in
theorem relFlatDistinct (A : (N.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι) :
    relFlat N.toCompleteMeasuredSubmoduleSystem n A ((subInProof_106 n N.o).pow ι) ≠ ∞ ∧
        relFlat N.toCompleteMeasuredSubmoduleSystem n ((subInProof_106 n N.o).pow ι) A ≠ ∞ := by
  rw [relFlat, relFlat, flatIdentity_8, cardIff_5, cardIff_5]
  exact N.fin _ hA

omit [DecidableEq n] [Nonempty n] in
theorem comapSubmoduleMemSublatticeSub (t : Matrix κ ι ℤ) (A : (N.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι)
    (B : (N.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub κ) (hB : B ∈ sublatticeSub_5 N n κ) : A ⊓ B.comap t ∈ sublatticeSub_5 N n ι := by
  rw [sublatticeSubIffFlat, OrderIso.map_inf, flatIdentity_2]
  exact N.inf_comap_mem _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubMembership_5 (t : Matrix κ ι ℤ) (A : (N.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι)
    (B : (N.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub κ) (hB : B ∈ sublatticeSub_5 N n κ) : A.map t ⊔ B ∈ sublatticeSub_5 N n κ := by
  rw [sublatticeSubIffFlat, OrderIso.map_sup, flat_map]
  exact N.map_sup_mem _ _ hA _ hB

omit [Nonempty n] in
theorem sublatticeSubMembership_16 [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ sublatticeSub_5 N n ι, A.map t ∈ sublatticeSub_5 N n κ) ∧ ∀ A ∈ sublatticeSub_5 N n ι,
        A.comap s ∈ sublatticeSub_5 N n κ := by
  refine ⟨fun A hA => ?_, fun A hA => ?_⟩
  · rw [sublatticeSubIffFlat, flat_map]
    exact (N.map_mem' _ _ (matrixEqOne_47 h)).1 _ hA
  · rw [sublatticeSubIffFlat, flatIdentity_2]
    exact (N.map_mem' _ _ (matrixEqOne_47 h)).2 _ hA

omit [DecidableEq n] [Nonempty n] in
theorem directSumSubmodulesMemSublattice_2 (A : (N.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι)
    (B : (N.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub κ)
    (hB : B ∈ sublatticeSub_5 N n κ) : A.directSum B ∈ sublatticeSub_5 N n (ι ⊕ κ) := by
  rw [sublatticeSubIffFlat, flatIdentity_4]
  exact SubSublatticeFinMapMemData.comapSubmoduleMembership_2 N _ (N.directSum_mem _ hA _ hB)

omit [DecidableEq n] in
theorem bMemSublatticeSub (A : ℕ → (N.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι) (B : (N.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent n).Sub ι)
    (hA : ∀ k, A k ∈ sublatticeSub_5 N n ι)
    (hB : Tendsto (fun k => relFlat N.toCompleteMeasuredSubmoduleSystem n (A k) B + relFlat N.toCompleteMeasuredSubmoduleSystem n B (A k)) atTop (𝓝 0)) :
    B ∈ sublatticeSub_5 N n ι := by
  refine N.closed (fun k => flat (A k)) (flat B) hA ((tendstoIff (n := n)).1 ?_)
  simpa only [relFlat, ENNReal.add_div] using hB

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubIdentity_6 (s t : ℝ) (ι : Type) [Fintype ι] (A : sublatticeSub_5 N n ι) :
    sublatticeSub_7 N n (s + t) ι A = sublatticeSub_7 N n s ι (sublatticeSub_7 N n t ι A) :=
  (sublatticeSub_11 N n ι).injective <| by rw [sublatticeSubEqShift, sublatticeSubEqShift, sublatticeSubEqShift,
                                    N.shift_add]

omit [DecidableEq n] [Nonempty n] in
theorem relFlatIdentity (s : ℝ) (ι : Type) [Fintype ι] (A B : sublatticeSub_5 N n ι) :
    relFlat N.toCompleteMeasuredSubmoduleSystem n (sublatticeSub_7 N n s ι A).1 (sublatticeSub_7 N n s ι B).1 =
        relFlat N.toCompleteMeasuredSubmoduleSystem n A.1 B.1 := by
  rw [relFlat, relFlat, flatEqShift, flatEqShift, N.rel_shift_shift]

omit [DecidableEq n] in
theorem sublatticeSubEqENNReal_2 (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    (subInProof_106 n N.o).pow ι ≤ (sublatticeSub_7 N n s ι ⟨_, sublatticeSubMembership_3 N n ι⟩).1 ∧
      relFlat N.toCompleteMeasuredSubmoduleSystem n (sublatticeSub_7 N n s ι ⟨_, sublatticeSubMembership_3 N n ι⟩).1 ((subInProof_106 n N.o).pow ι) =
        ENNReal.ofReal (s * Fintype.card ι) := by
  have e : (N.shift s (ι × n) ⟨flat ((subInProof_106 n N.o).pow ι), sublatticeSubMembership_3 N n ι⟩).1 =
      (N.shift s (ι × n) ⟨N.o.pow (ι × n), N.pow_mem (ι × n)⟩).1 :=
          SubSublatticeFinMapMemData.shiftIdentity_4 N s (flatIdentity_8 ι) _ _
  refine ⟨flat.le_iff_le.1 ?_, ?_⟩
  · rw [flatEqShift, e, flatIdentity_8]
    exact (N.pow_le_shift_and_rel_eq s (ι × n) hs).1
  · rw [relFlat, flatEqShift, e, flatIdentity_8, (N.pow_le_shift_and_rel_eq s (ι × n) hs).2, Fintype.card_prod,
        Nat.cast_mul,
      ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right cardNeZero_12 cardDistinct_3]

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubIdentity_3 (s : ℝ) (t : Matrix κ ι ℤ) (A : sublatticeSub_5 N n ι) (B : sublatticeSub_5 N n κ) :
    (sublatticeSub_7 N n s κ ⟨_, sublatticeSubMembership_5 N n t A.1 A.2 B.1 B.2⟩).1 =
      (sublatticeSub_7 N n s ι A).1.map t ⊔ (sublatticeSub_7 N n s κ B).1 := flat.injective <| by
  rw [flatEqShift]
  refine (SubSublatticeFinMapMemData.shiftIdentity_4 N s (by rw [OrderIso.map_sup, flat_map]) _
    (N.map_sup_mem (matrixInProof_307 n t) _ A.2 _ B.2)).trans
    ((N.shift_map_sup s (matrixInProof_307 n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_sup, flat_map, flatEqShift, flatEqShift]

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubIdentity_2 (s : ℝ) (t : Matrix κ ι ℤ) (A : sublatticeSub_5 N n ι) (B : sublatticeSub_5 N n κ) :
    (sublatticeSub_7 N n s ι ⟨_, comapSubmoduleMemSublatticeSub N n t A.1 A.2 B.1 B.2⟩).1 =
      (sublatticeSub_7 N n s ι A).1 ⊓ (sublatticeSub_7 N n s κ B).1.comap t := flat.injective <| by
  rw [flatEqShift]
  refine (SubSublatticeFinMapMemData.shiftIdentity_4 N s (by rw [OrderIso.map_inf, flatIdentity_2]) _
    (N.inf_comap_mem (matrixInProof_307 n t) _ A.2 _ B.2)).trans
    ((N.shift_inf_comap s (matrixInProof_307 n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_inf, flatIdentity_2, flatEqShift, flatEqShift]

omit [Nonempty n] in
theorem sublatticeSubIdentity_4 (r : ℝ) [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ)
    (h : t * s = 1)
    (A : sublatticeSub_5 N n ι) :
    (sublatticeSub_7 N n r κ ⟨_, (sublatticeSubMembership_16 N n t s h).1 A.1 A.2⟩).1 =
        (sublatticeSub_7 N n r ι A).1.map t ∧
      (sublatticeSub_7 N n r κ ⟨_, (sublatticeSubMembership_16 N n t s h).2 A.1 A.2⟩).1 =
          (sublatticeSub_7 N n r ι A).1.comap s := by
  have h' := matrixEqOne_47 (n := n) h
  refine ⟨flat.injective ?_, flat.injective ?_⟩
  · rw [flatEqShift]
    refine (SubSublatticeFinMapMemData.shiftIdentity_4 N r (flat_map t A.1) _ ((N.map_mem' _ _ h').1 _ A.2)).trans
      ((N.shift_map_and_comap r _ _ h' ⟨flat A.1, A.2⟩).1.trans ?_)
    rw [flat_map, flatEqShift]
  · rw [flatEqShift]
    refine (SubSublatticeFinMapMemData.shiftIdentity_4 N r (flatIdentity_2 s A.1) _ ((N.map_mem' _ _ h').2 _ A.2)).trans
      ((N.shift_map_and_comap r _ _ h' ⟨flat A.1, A.2⟩).2.trans ?_)
    rw [flatIdentity_2, flatEqShift]

omit [DecidableEq n] [Nonempty n] in
theorem sublatticeSubIdentity_5 (r : ℝ) (A : sublatticeSub_5 N n ι) (B : sublatticeSub_5 N n κ) :
    (sublatticeSub_7 N n r (ι ⊕ κ) ⟨_, directSumSubmodulesMemSublattice_2 N n A.1 A.2 B.1 B.2⟩).1 =
      (sublatticeSub_7 N n r ι A).1.directSum (sublatticeSub_7 N n r κ B).1 := flat.injective <| by
  rw [flatEqShift]
  refine (SubSublatticeFinMapMemData.shiftIdentity_4 N r (flatIdentity_4 A.1 B.1) _
    (SubSublatticeFinMapMemData.comapSubmoduleMembership_2 N _ (N.directSum_mem (flat A.1) A.2 (flat B.1) B.2))).trans
    ((SubSublatticeFinMapMemData.shiftIdentity_23 N r (Equiv.sumProdDistrib ι κ n).symm
      ⟨_, N.directSum_mem (flat A.1) A.2 (flat B.1) B.2⟩).trans ?_)
  rw [N.shift_directSum r ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩, flatIdentity_4, flatEqShift, flatEqShift]

def SubSublatticeFinMapMemData.existsSubalgebraAlgebraicIndependent : LatticeSystem.{0} ℤ where
  toCompleteMeasuredSubmoduleSystem := StrictSubRelRelMapData.existsSubalgebraAlgebraicIndependent N.toCompleteMeasuredSubmoduleSystem n
  o := subInProof_106 n N.o
  L := sublatticeSub_5 N n
  pow_mem := sublatticeSubMembership_3 N n
  fin := relFlatDistinct N n
  inf_comap_mem := comapSubmoduleMemSublatticeSub N n
  map_sup_mem := sublatticeSubMembership_5 N n
  map_mem' := sublatticeSubMembership_16 N n
  directSum_mem := directSumSubmodulesMemSublattice_2 N n
  closed := bMemSublatticeSub N n
  shift := sublatticeSub_7 N n
  shift_add := sublatticeSubIdentity_6 N n
  rel_shift_shift := relFlatIdentity N n
  pow_le_shift_and_rel_eq := sublatticeSubEqENNReal_2 N n
  shift_map_sup := fun s {_ _} [_] [_] t A B => sublatticeSubIdentity_3 N n s t A B
  shift_inf_comap := fun s {_ _} [_] [_] t A B => sublatticeSubIdentity_2 N n s t A B
  shift_map_and_comap := fun r {_ _} [_] [_] [_] t s h A => sublatticeSubIdentity_4 N n r t s h A
  shift_directSum := fun r {_ _} [_] [_] A B => sublatticeSubIdentity_5 N n r A B

end LatticeSystem

end Arithmetic.AllDegreesForm

end

end

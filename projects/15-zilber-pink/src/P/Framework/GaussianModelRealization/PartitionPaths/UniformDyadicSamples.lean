module

public import P.Framework.GaussianModelRealization.PartitionPaths.PartitionPathsAndColumnAxioms
import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr
import P.Framework.GaussianModelRealization.PartitionPaths.UniformMordellCountSharpEqRoot
import P.Framework.GaussianModelRealization.PartitionPaths.DetLogIff
import P.Framework.GaussianModelRealization.PartitionPaths.IntegrableOnEqSucc

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

abbrev MatrixAckData (I : Finset BinaryIndex) : Type := (n : I) → Fin (CoordinateAlphabet.size (n : BinaryIndex))

def UniformDyadicSample (I : Finset BinaryIndex) (j : ℕ) : Type :=
  {ω : Fin (2 ^ j) → MatrixAckData I // ∀ a, #{i | ω i = a} * Fintype.card (MatrixAckData I) = 2 ^ j}

instance (I : Finset BinaryIndex) (j : ℕ) : Fintype (UniformDyadicSample I j) := inferInstanceAs (Fintype {_ω // _})
instance (I : Finset BinaryIndex) (j : ℕ) : DecidableEq (UniformDyadicSample I j) :=
  inferInstanceAs (DecidableEq {_ω // _})

abbrev OnePointZModCondition (I : Finset BinaryIndex) (j : ℕ) : Type := Fin (2 ^ j) → Finset (MatrixAckData I)

variable {I J : Finset BinaryIndex} {j : ℕ}

open Classical in
def idealInclusion (Y : SamplePartition BinaryIndex) (a : MatrixAckData I) : Finset (MatrixAckData I) :=
  univ.filter fun b => Y (extendByZero I a) (extendByZero I b)

def UniformDyadicSample.lab (Y : SamplePartition BinaryIndex) (ω : UniformDyadicSample I j) : OnePointZModCondition I j := fun i => idealInclusion Y (ω.1 i)

def logUniv_2 (Y : SamplePartition BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) : ℝ :=
  Real.log #(univ.image (UniformDyadicSample.lab Y : UniformDyadicSample I j → OnePointZModCondition I j))

def submoduleRatFunc (I : Finset BinaryIndex) (j : ℕ) : ℝ := Real.log (Fintype.card (UniformDyadicSample I j))

def derivMemW (j : ℕ) : ℝ := √(2 / 2 ^ j)

def ioiLogUniv (x : PartitionPath BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) : ℝ :=
  derivMemW j / 2 * ∫ t in Set.Ioi (0 : ℝ), logUniv_2 (x t) I j

def RenamingCondition_2 (x : PartitionPath BinaryIndex) (E : Finset ℝ) : Prop :=
  (∀ e ∈ E, 0 < e) ∧ ∀ s t, 0 < s → s ≤ t → (∀ e ∈ E, e < s ∨ t ≤ e) → x s = x t

theorem UniformDyadicSample.cardEqPow (g : Equiv.Perm (Fin (2 ^ j))) (ω : UniformDyadicSample I j) (a : MatrixAckData I) :
    #{i | ω.1 (g⁻¹ i) = a} * Fintype.card (MatrixAckData I) = 2 ^ j :=
  EqOfMulEqMulRightCardSubtypeTheory.AbelianVarietyMatrixPointsIntCast.putGt ω.2 g⁻¹ a

instance : MulAction (Equiv.Perm (Fin (2 ^ j))) (UniformDyadicSample I j) where
  smul g ω := ⟨fun i => ω.1 (g⁻¹ i), ω.cardEqPow g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem UniformDyadicSample.cMFieldPropertiesEq (g : Equiv.Perm (Fin (2 ^ j))) (ω : UniformDyadicSample I j) (i) :
    (g • ω).1 i = ω.1 (g⁻¹ i) := rfl

theorem UniformDyadicSample.labIdentity_9 (Y : SamplePartition BinaryIndex) (g : Equiv.Perm (Fin (2 ^ j))) (ω : UniformDyadicSample I j) :
    (g • ω).lab Y = fun i => ω.lab Y (g⁻¹ i) := rfl

theorem UniformDyadicSample.resultantMembership (h : I ⊆ J) (ω : UniformDyadicSample J j) (a : MatrixAckData I) :
    #{i | (fun n : I => ω.1 i ⟨n, h n.2⟩) = a} * Fintype.card (MatrixAckData I) = 2 ^ j :=
  EqOfMulEqMulRightCardSubtypeTheory.AbelianVarietyMatrixPointsIntCast.map (A := MatrixAckData J) (B := MatrixAckData I) (r := fun b (n : I) => b ⟨n, h n.2⟩)
    ω.2 (EqOfMulEqMulRightCardSubtypeTheory.cardInProof_57 (X := fun n : BinaryIndex => Fin (CoordinateAlphabet.size n)) h) a

def UniformDyadicSample.restrict (h : I ⊆ J) (ω : UniformDyadicSample J j) : UniformDyadicSample I j :=
  ⟨fun i n => ω.1 i ⟨n, h n.2⟩, ω.resultantMembership h⟩

private theorem cardIdentity_90 (h : #I ≤ j) :
    Fintype.card (Fin (2 ^ j)) = 2 ^ (j - #I) * Fintype.card (MatrixAckData I) := by
  have : ∀ n : I, Fintype.card (Fin (CoordinateAlphabet.size (n : BinaryIndex))) = 2 := fun _ => Fintype.card_fin 2
  rw [Fintype.card_fin, Fintype.card_pi, Finset.prod_congr rfl fun n _ => this n, prod_const,
    card_univ, Fintype.card_coe, ← pow_add, Nat.sub_add_cancel h]

private theorem diteEqLeftEq_2 (a : MatrixAckData I) (n : I) : extendByZero I a n = a n := by
  simp [extendByZero]

private theorem injectiveSizeCarrier : Function.Injective (extendByZero I : MatrixAckData I → SampleSpace BinaryIndex) :=
  fun a b h => funext fun n => by simpa [diteEqLeftEq_2] using congrFun h n

private theorem idealInclusionIffLow {Y : SamplePartition BinaryIndex} {a b : MatrixAckData I} :
    idealInclusion Y a = idealInclusion Y b ↔ Y (extendByZero I a) (extendByZero I b) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hb : b ∈ idealInclusion Y b := by simp [idealInclusion]
    rw [← h] at hb
    simpa [idealInclusion] using hb
  · ext c
    simp only [idealInclusion, mem_filter, mem_univ, true_and]
    exact ⟨Y.trans' (Y.symm' h), Y.trans' h⟩

private theorem UniformDyadicSample.labIff {Y : SamplePartition BinaryIndex} {ω ω' : UniformDyadicSample I j} :
    ω.lab Y = ω'.lab Y ↔ ∀ i, Y (extendByZero I (ω.1 i)) (extendByZero I (ω'.1 i)) := by
  simp only [UniformDyadicSample.lab, funext_iff, idealInclusionIffLow]

theorem UniformDyadicSample.nonempty_of_isPushforward (h : #I ≤ j) : Nonempty (UniformDyadicSample I j) := by
  obtain ⟨ω, hω⟩ := EqOfMulEqMulRightCardSubtypeTheory.existsCard (cardIdentity_90 h)
  exact ⟨⟨ω, fun a => (hω a).trans (Fintype.card_fin _)⟩⟩

instance : MulAction.IsPretransitive (Equiv.Perm (Fin (2 ^ j))) (UniformDyadicSample I j) where
  exists_smul_eq ω ω' := by
    obtain ⟨σ, hσ⟩ := EqOfMulEqMulRightCardSubtypeTheory.AbelianVarietyMatrixPointsIntCast.atTopIdentity_2 ω.2 ω'.2
    exact ⟨σ⁻¹, Subtype.ext (funext hσ)⟩

theorem existsElimInrMatrix {x : PartitionPath BinaryIndex} (hx : x.IsFinitelySupportedFiltration) : ∃ E, RenamingCondition_2 x E := by
  obtain ⟨I, hI⟩ := hx
  classical
  refine ⟨(hI.finite.toFinset.image fun Y => sSup {u | x u = Y}).filter (0 < ·),
    fun e he => (mem_filter.1 he).2, fun s t hs hst hE => by_contra fun hNeInProof => ?_⟩
  obtain ⟨ε, hε, hc⟩ := hI.left t
  have hubImpl : ∀ u, x u = x s → u ≤ t - ε := fun u hu => by
    by_contra hlt
    rcases le_or_gt u t with hut | htu
    · exact hNeInProof (hu.symm.trans (hc u ⟨by linarith, hut⟩))
    · exact hNeInProof (le_antisymm (hI.mono hst) ((hI.mono htu.le).trans hu.le))
  have h1 : s ≤ sSup {u | x u = x s} := le_csSup ⟨t - ε, hubImpl⟩ rfl
  have h2 : sSup {u | x u = x s} ≤ t - ε := csSup_le ⟨s, rfl⟩ hubImpl
  rcases hE _ (mem_filter.2 ⟨mem_image.2 ⟨x s, by simp, rfl⟩, hs.trans_le h1⟩) with h | h <;>
    linarith

theorem RenamingCondition_2.mono {x : PartitionPath BinaryIndex} {E E' : Finset ℝ} (h : RenamingCondition_2 x E) (hE : E ⊆ E')
    (h' : ∀ e ∈ E', 0 < e) : RenamingCondition_2 x E' :=
  ⟨h', fun s t hs hst hEImpl => h.2 s t hs hst fun e he => hEImpl e (hE he)⟩

theorem UniformDyadicSample.injectiveCMFieldProperties : Function.Injective (UniformDyadicSample.lab ⊥ : UniformDyadicSample I j → OnePointZModCondition I j) :=
  fun _ _ h => Subtype.ext (funext fun i => injectiveSizeCarrier (UniformDyadicSample.labIff.1 h i))

theorem UniformDyadicSample.labIdentity_7 {Y Y' : SamplePartition BinaryIndex} (h : Y ≤ Y') {ω ω' : UniformDyadicSample I j}
    (e : ω.lab Y = ω'.lab Y) : ω.lab Y' = ω'.lab Y' :=
  UniformDyadicSample.labIff.2 fun i => h (UniformDyadicSample.labIff.1 e i)

theorem UniformDyadicSample.labIffFinrankBound_2 (h : I ⊆ J) {Y : SamplePartition BinaryIndex} (hY : Y.IsSupportedOn I) (ω ω' : UniformDyadicSample J j) :
    ω.lab Y = ω'.lab Y ↔ (ω.restrict h).lab Y = (ω'.restrict h).lab Y := by
  have k : ∀ b : MatrixAckData J, Y (extendByZero J b) (extendByZero I fun n : I => b ⟨n, h n.2⟩) :=
    fun b => hY (ElimCondition.valuationBoundIff.2 fun n hn => by simp [extendByZero, hn, h hn])
  simp only [UniformDyadicSample.labIff]
  exact forall_congr' fun i => ⟨fun e => Y.trans' (Y.symm' (k _)) (Y.trans' e (k _)),
    fun e => Y.trans' (k _) (Y.trans' e (Y.symm' (k _)))⟩

theorem logUnivEqZero : logUniv_2 ⊤ I j = 0 := by
  have : #(univ.image (UniformDyadicSample.lab ⊤ : UniformDyadicSample I j → OnePointZModCondition I j)) ≤ 1 := card_le_one.2 (by
    simp only [mem_image, mem_univ, true_and]
    rintro _ ⟨ω, rfl⟩ _ ⟨ω', rfl⟩
    exact UniformDyadicSample.labIff.2 fun _ => trivial)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [logUniv_2, h]

theorem elimInrBound (I : Finset BinaryIndex) : ∃ C : ℝ, ∀ (Y : SamplePartition BinaryIndex) (j : ℕ), #I ≤ j →
    |logUniv_2 Y I j - 2 ^ j * partitionEntropy I Y| ≤ C * (j + 1) := by
  refine ⟨Fintype.card (MatrixAckData I), fun Y j h => ?_⟩
  have key := EqOfMulEqMulRightCardSubtypeTheory.logCard_11 (by positivity) (cardIdentity_90 h) (idealInclusion Y)
  have e2 : ∀ a : MatrixAckData I, ({b | idealInclusion Y b = idealInclusion Y a} : Finset _) = idealInclusion Y a := fun a => by
    ext b; rw [mem_filter, idealInclusionIffLow]; simp [idealInclusion, Y.comm']
  simp only [e2, Fintype.card_fin] at key
  have e1 : univ.image (UniformDyadicSample.lab Y : UniformDyadicSample I j → OnePointZModCondition I j) =
      (EqOfMulEqMulRightCardSubtypeTheory.uniformMordellCountSharpEqRoot _ _ (2 ^ j)).image (idealInclusion Y ∘ ·) := by
    ext L
    simp only [mem_image, mem_univ, true_and, EqOfMulEqMulRightCardSubtypeTheory.iffStirling]
    exact ⟨fun ⟨ω, h⟩ => ⟨ω.1, ω.2, h⟩, fun ⟨ω, hω, h⟩ => ⟨⟨ω, hω⟩, h⟩⟩
  have hl : Real.log ((2 ^ (j - #I) : ℕ) : ℝ) ≤ j := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have := Real.log_two_lt_d9
    have : ((j - #I : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j #I
    calc ((j - #I : ℕ) : ℝ) * Real.log 2 ≤ (j - #I : ℕ) * 1 :=
          mul_le_mul_of_nonneg_left (by norm_num at *; linarith) (Nat.cast_nonneg _)
      _ ≤ j := by linarith
  have e3Impl : partitionEntropy I Y = univ.expect fun a => -Real.log ((idealInclusion Y a).dens : ℝ) := rfl
  rw [logUniv_2, e1, e3Impl]
  rw [Nat.cast_pow, Nat.cast_ofNat] at key
  exact key.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem succIdentity {x : PartitionPath BinaryIndex} (hx : x.IsFinitelySupportedFiltration) {n : ℕ} (e : Fin (n + 1) → ℝ)
    (he : StrictMono e) (h0 : e 0 = 0)
    (hE : RenamingCondition_2 x (univ.image fun α : Fin n => e α.succ)) (I : Finset BinaryIndex) (j : ℕ) :
    ioiLogUniv x I j =
      derivMemW j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * logUniv_2 (x (e α.succ)) I j := by
  obtain ⟨I', hI⟩ := hx
  have hb : ∀ s t, 0 < s → s ≤ t → (∀ β : Fin n, e β.succ < s ∨ t ≤ e β.succ) → x s = x t :=
    fun s t hs hst h => hE.2 s t hs hst fun _ hu => by
      obtain ⟨β, -, rfl⟩ := mem_image.1 hu
      exact h β
  unfold ioiLogUniv
  rw [← h0, (EqOfMulEqMulRightCardSubtypeTheory.integrableOnEqSucc e he.monotone _ (fun α t ht => ?_)
    fun t ht => ?_).2]
  · have := he.monotone (Fin.zero_le α.castSucc)
    rw [hb t _ (by linarith [ht.1]) ht.2 fun β => ?_]
    rcases lt_or_ge β α with hβ | hβ
    · exact Or.inl ((he.monotone (Fin.succ_le_castSucc_iff.2 hβ)).trans_lt ht.1)
    · exact Or.inr (he.monotone (Fin.succ_le_succ_iff.2 hβ))
  · obtain ⟨t0, ht0Impl⟩ := hI.high
    have := he.monotone (Fin.zero_le (Fin.last n))
    rw [hb t (max t t0) (by linarith) (le_max_left _ _)
      fun β => Or.inl ((he.monotone (Fin.le_last _)).trans_lt ht),
      top_unique (ht0Impl.ge.trans (hI.mono (le_max_right _ _))), logUnivEqZero]

theorem derivationIdentity (hj : #I ≤ j) {q : ℕ} (Y : Fin (q + 1) → SamplePartition BinaryIndex) (hY : Monotone Y)
    (h0 : Y 0 ≤ coordinatePartition I) (hq : Y (Fin.last q) = ⊤) :
    ∃ (n : Fin q → ℕ) (e : UniformDyadicSample I j ≃ ∀ i, Fin (n i)),
      (∀ i, Real.log (n i) = logUniv_2 (Y i.castSucc) I j - logUniv_2 (Y i.succ) I j) ∧
      ∀ m ω ω', ω.lab (Y m) = ω'.lab (Y m) ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  have := UniformDyadicSample.nonempty_of_isPushforward hj
  obtain ⟨n, e, hn, he⟩ := EqOfMulEqMulRightCardSubtypeTheory.derivationIdentity (X := UniformDyadicSample I j)
    (G := Equiv.Perm (Fin (2 ^ j))) (fun m => UniformDyadicSample.lab (Y m))
    (fun m g ω ω' => by
      show (g • ω).lab (Y m) = (g • ω').lab (Y m) ↔ ω.lab (Y m) = ω'.lab (Y m)
      rw [UniformDyadicSample.labIff, UniformDyadicSample.labIff]
      exact ⟨fun h i => by simpa [UniformDyadicSample.cMFieldPropertiesEq] using h (g i), fun h i => h _⟩)
    (fun _ _ _ => UniformDyadicSample.labIdentity_7 (hY Fin.castSucc_lt_succ.le))
    (fun ω ω' h => Subtype.ext (funext fun i => funext fun a => by
      simpa [diteEqLeftEq_2] using ElimCondition.valuationBoundIff.1 (h0 (UniformDyadicSample.labIff.1 h i)) a a.2))
    (fun ω ω' => by rw [hq]; exact UniformDyadicSample.labIff.2 fun _ => trivial)
  refine ⟨n, e, fun i => ?_, he⟩
  have pos : ∀ m, 0 < #(univ.image (UniformDyadicSample.lab (Y m) : UniformDyadicSample I j → OnePointZModCondition I j)) :=
    fun _ => (univ_nonempty.image _).card_pos
  have h := hn i
  have hni : n i ≠ 0 := fun h' => (pos i.castSucc).ne' (by rw [h, h', zero_mul])
  rw [logUniv_2, logUniv_2, h, Nat.cast_mul, Real.log_mul (by exact_mod_cast hni)
    (by exact_mod_cast (pos _).ne'), add_sub_cancel_right]

private theorem existsEquivPerm_6 {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I) :
    ∃ τ : Equiv.Perm (MatrixAckData I), ∀ a, extendByZero I (τ a) = g (extendByZero I a) := by
  have key : ∀ a : MatrixAckData I, extendByZero I (fun n : I => g (extendByZero I a) n) = g (extendByZero I a) :=
    fun a => funext fun n => by
      by_cases hn : n ∈ I
      · simp [extendByZero, hn]
      · simp [extendByZero, hn, ElimCondition.iffElimCondition.1 (hg.1 (extendByZero I a)) n hn]
  have inj : Function.Injective fun a : MatrixAckData I => fun n : I => g (extendByZero I a) n :=
    fun a b h => injectiveSizeCarrier (g.injective (by
      rw [← key a, ← key b]; exact congrArg (extendByZero I) h))
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), key⟩

theorem elimInrIffLab {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I) (j : ℕ) :
    ∃ e : UniformDyadicSample I j ≃ UniformDyadicSample I j, ∀ (Y : SamplePartition BinaryIndex) ω ω',
      (e ω).lab (Y.move g) = (e ω').lab (Y.move g) ↔ ω.lab Y = ω'.lab Y := by
  obtain ⟨τ, hτ⟩ := existsEquivPerm_6 hg
  let f (τ : Equiv.Perm (MatrixAckData I)) (ω : UniformDyadicSample I j) : UniformDyadicSample I j :=
    ⟨fun i => τ (ω.1 i), EqOfMulEqMulRightCardSubtypeTheory.AbelianVarietyMatrixPointsIntCast.equivEqSymmApplyGt ω.2 τ⟩
  let e : UniformDyadicSample I j ≃ UniformDyadicSample I j := ⟨f τ, f τ.symm,
    fun ω => Subtype.ext (funext fun _ => τ.symm_apply_apply _),
    fun ω => Subtype.ext (funext fun _ => τ.apply_symm_apply _)⟩
  have he : ∀ ω i, (e ω).1 i = τ (ω.1 i) := fun _ _ => rfl
  exact ⟨e, fun Y ω ω' => by
    simp only [UniformDyadicSample.labIff, he, hτ, ElimCondition.elimInrIff, Equiv.symm_apply_apply]⟩

theorem renamingInProof {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I) (h : I ⊆ J) :
    Renaming g J :=
  ElimCondition.renamingInProof hg h

end ArithmeticProofFramework.FlatRealization

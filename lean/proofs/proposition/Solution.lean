-- trureturing-ref: 8b013adf0d46334d0e3a1b2bbf58506cb15727e8
import Target
import D5.S3.Combinatorics.Graph.DegreeSpread.CaroZarb

open CaroZarb
open scoped Classical

private theorem problem35BackNeighbors_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (order : Fin n ≃ Fin n) (i : Fin n) :
    caroZarb35BackNeighbors G order i = backNeighbors G order i := by
  ext v
  simp only [caroZarb35BackNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_backNeighbors]

private theorem problem35SaturatedOrder_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (d : ℕ) (order : Fin n ≃ Fin n) :
    caroZarb35SaturatedOrder G d order ↔ IsSaturatedOrder G d order := by
  change (∀ i : Fin n, (caroZarb35BackNeighbors G order i).card = min d i.val) ↔
    (∀ i : Fin n, (backNeighbors G order i).card = min d i.val)
  simp only [problem35BackNeighbors_eq]

private theorem problem35Maximal_iff {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :
    (∃ order : Fin n ≃ Fin n, caroZarb35SaturatedOrder G d order) ↔
      IsMaximalDegenerate G d := by
  have hUpstream : (∃ order : Fin n ≃ Fin n, IsSaturatedOrder G d order) ↔
      IsMaximalDegenerate G d := isMaximalDegenerate_iff_exists_saturatedOrder.symm
  simpa only [problem35SaturatedOrder_iff] using hUpstream

private theorem problem35Tree_iff {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :
    caroZarb35IsDTree G d ↔ IsDTree G d := by
  constructor
  · rintro ⟨hd, order, hSat, hClique⟩
    refine ⟨hd, order, (problem35SaturatedOrder_iff G d order).mp hSat, ?_⟩
    intro i hi
    rw [← problem35BackNeighbors_eq G order i]
    exact hClique i hi
  · rintro ⟨hd, order, hSat, hClique⟩
    refine ⟨hd, order, (problem35SaturatedOrder_iff G d order).mpr hSat, ?_⟩
    intro i hi
    rw [problem35BackNeighbors_eq G order i]
    exact hClique i hi

private theorem problem35DegreeSpread_eq {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    caroZarb35DegreeSpread G k = G.degreeSpread k := rfl

private theorem problem35MD_eq (n d k : ℕ) : caroZarb35MD n d k = CaroZarb.MD n d k := by
  change sInf {s | ∃ G : SimpleGraph (Fin n),
    (∃ order : Fin n ≃ Fin n, caroZarb35SaturatedOrder G d order) ∧
      caroZarb35DegreeSpread G k = s} =
    sInf {s | ∃ G : SimpleGraph (Fin n), IsMaximalDegenerate G d ∧ G.degreeSpread k = s}
  refine congrArg (fun spreads : Set ℕ => sInf spreads) (Set.ext fun s => ?_)
  simp only [Set.mem_setOf_eq, problem35Maximal_iff, problem35DegreeSpread_eq]

private theorem problem35MT_eq (n d k : ℕ) : caroZarb35MT n d k = CaroZarb.MT n d k := by
  change sInf {s | ∃ G : SimpleGraph (Fin n),
    caroZarb35IsDTree G d ∧ caroZarb35DegreeSpread G k = s} =
    sInf {s | ∃ G : SimpleGraph (Fin n), IsDTree G d ∧ G.degreeSpread k = s}
  refine congrArg (fun spreads : Set ℕ => sInf spreads) (Set.ext fun s => ?_)
  simp only [Set.mem_setOf_eq, problem35Tree_iff, problem35DegreeSpread_eq]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro d k _
  simpa only [problem35MT_eq, problem35MD_eq] using
    (CaroZarb.exists_normalized_limits (d := d) k)

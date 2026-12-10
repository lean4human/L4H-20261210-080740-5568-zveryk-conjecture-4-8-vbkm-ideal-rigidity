-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.VertexAlgebra.Sectors.ZverykIdealRigidityRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro conjecture
  apply D5.S3.VertexAlgebra.Sectors.ZverykIdealRigidityRefutation.result
  intro I J H V _ _ _ _ F
  cases F with
  | mk pairing coroot root degree central virRoot =>
    exact conjecture I J H V
      (ZverykC48.EnhancedCartanData.mk pairing coroot root degree central virRoot)

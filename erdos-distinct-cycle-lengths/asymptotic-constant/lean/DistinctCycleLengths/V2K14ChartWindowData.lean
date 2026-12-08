module
public import DistinctCycleLengths.V2K14ChartWindow

/-! Window bounds on all fixed nonlinear charts, checked on their edge data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Window
open V2K14Fixed

private theorem sphere0 : sphereCheck sphereRow00 = true := by decide +kernel

private theorem sphere1 : sphereCheck sphereRow01 = true := by decide +kernel

private theorem sphere2 : sphereCheck sphereRow02 = true := by decide +kernel

private theorem sphere3 : sphereCheck sphereRow03 = true := by decide +kernel

private theorem sphere4 : sphereCheck sphereRow04 = true := by decide +kernel

private theorem sphere5 : sphereCheck sphereRow05 = true := by decide +kernel

private theorem sphere6 : sphereCheck sphereRow06 = true := by decide +kernel

private theorem sphere7 : sphereCheck sphereRow07 = true := by decide +kernel

private theorem sphere8 : sphereCheck sphereRow08 = true := by decide +kernel

private theorem sphere9 : sphereCheck sphereRow09 = true := by decide +kernel

private theorem sphere10 : sphereCheck sphereRow10 = true := by decide +kernel

private theorem sphere11 : sphereCheck sphereRow11 = true := by decide +kernel

private theorem sphere12 : sphereCheck sphereRow12 = true := by decide +kernel

private theorem sphere13 : sphereCheck sphereRow13 = true := by decide +kernel

private theorem sphere14 : sphereCheck sphereRow14 = true := by decide +kernel

private theorem sphere15 : sphereCheck sphereRow15 = true := by decide +kernel

private theorem sphere16 : sphereCheck sphereRow16 = true := by decide +kernel

private theorem sphere17 : sphereCheck sphereRow17 = true := by decide +kernel

private theorem sphere18 : sphereCheck sphereRow18 = true := by decide +kernel

private theorem sphere19 : sphereCheck sphereRow19 = true := by decide +kernel

private theorem sphere20 : sphereCheck sphereRow20 = true := by decide +kernel

private theorem sphere21 : sphereCheck sphereRow21 = true := by decide +kernel

private theorem sphere22 : sphereCheck sphereRow22 = true := by decide +kernel

private theorem sphere23 : sphereCheck sphereRow23 = true := by decide +kernel

private theorem sphere24 : sphereCheck sphereRow24 = true := by decide +kernel

private theorem sphere25 : sphereCheck sphereRow25 = true := by decide +kernel

private theorem sphere26 : sphereCheck sphereRow26 = true := by decide +kernel

private theorem sphere27 : sphereCheck sphereRow27 = true := by decide +kernel

private theorem sphere28 : sphereCheck sphereRow28 = true := by decide +kernel

private theorem sphere29 : sphereCheck sphereRow29 = true := by decide +kernel

private theorem sphere30 : sphereCheck sphereRow30 = true := by decide +kernel

private theorem sphere31 : sphereCheck sphereRow31 = true := by decide +kernel

private theorem sphere32 : sphereCheck sphereRow32 = true := by decide +kernel

private theorem sphere33 : sphereCheck sphereRow33 = true := by decide +kernel

theorem sphere_data : sphereRows.all sphereCheck = true := by
  simp [sphereRows,sphere0,sphere1,sphere2,sphere3,sphere4,sphere5,sphere6,sphere7,sphere8,sphere9,sphere10,sphere11,sphere12,sphere13,sphere14,sphere15,sphere16,sphere17,sphere18,sphere19,sphere20,sphere21,sphere22,sphere23,sphere24,sphere25,sphere26,sphere27,sphere28,sphere29,sphere30,sphere31,sphere32,sphere33]

private theorem product0 : (fun (r : ProductRow) => endpointOK r.base twiceCenter) productRow00 = true := by decide +kernel

private theorem product1 : (fun (r : ProductRow) => endpointOK r.base twiceCenter) productRow01 = true := by decide +kernel

private theorem product2 : (fun (r : ProductRow) => endpointOK r.base twiceCenter) productRow02 = true := by decide +kernel

private theorem product3 : (fun (r : ProductRow) => endpointOK r.base twiceCenter) productRow03 = true := by decide +kernel

private theorem product4 : (fun (r : ProductRow) => endpointOK r.base twiceCenter) productRow04 = true := by decide +kernel

private theorem product5 : (fun (r : ProductRow) => endpointOK r.base twiceCenter) productRow05 = true := by decide +kernel

theorem product_data : productRows.all (fun (r : ProductRow) => endpointOK r.base twiceCenter) = true := by
  simp [productRows,product0,product1,product2,product3,product4,product5]

private theorem simplex0 : simplexCheck simplexRow00 = true := by decide +kernel

private theorem simplex1 : simplexCheck simplexRow01 = true := by decide +kernel

private theorem simplex2 : simplexCheck simplexRow02 = true := by decide +kernel

private theorem simplex3 : simplexCheck simplexRow03 = true := by decide +kernel

private theorem simplex4 : simplexCheck simplexRow04 = true := by decide +kernel

private theorem simplex5 : simplexCheck simplexRow05 = true := by decide +kernel

private theorem simplex6 : simplexCheck simplexRow06 = true := by decide +kernel

private theorem simplex7 : simplexCheck simplexRow07 = true := by decide +kernel

private theorem simplex8 : simplexCheck simplexRow08 = true := by decide +kernel

private theorem simplex9 : simplexCheck simplexRow09 = true := by decide +kernel

private theorem simplex10 : simplexCheck simplexRow10 = true := by decide +kernel

private theorem simplex11 : simplexCheck simplexRow11 = true := by decide +kernel

private theorem simplex12 : simplexCheck simplexRow12 = true := by decide +kernel

private theorem simplex13 : simplexCheck simplexRow13 = true := by decide +kernel

private theorem simplex14 : simplexCheck simplexRow14 = true := by decide +kernel

private theorem simplex15 : simplexCheck simplexRow15 = true := by decide +kernel

private theorem simplex16 : simplexCheck simplexRow16 = true := by decide +kernel

private theorem simplex17 : simplexCheck simplexRow17 = true := by decide +kernel

private theorem simplex18 : simplexCheck simplexRow18 = true := by decide +kernel

private theorem simplex19 : simplexCheck simplexRow19 = true := by decide +kernel

private theorem simplex20 : simplexCheck simplexRow20 = true := by decide +kernel

private theorem simplex21 : simplexCheck simplexRow21 = true := by decide +kernel

private theorem simplex22 : simplexCheck simplexRow22 = true := by decide +kernel

private theorem simplex23 : simplexCheck simplexRow23 = true := by decide +kernel

private theorem simplex24 : simplexCheck simplexRow24 = true := by decide +kernel

private theorem simplex25 : simplexCheck simplexRow25 = true := by decide +kernel

private theorem simplex26 : simplexCheck simplexRow26 = true := by decide +kernel

private theorem simplex27 : simplexCheck simplexRow27 = true := by decide +kernel

private theorem simplex28 : simplexCheck simplexRow28 = true := by decide +kernel

private theorem simplex29 : simplexCheck simplexRow29 = true := by decide +kernel

theorem simplex_data : simplexRows.all simplexCheck = true := by
  simp [simplexRows,simplex0,simplex1,simplex2,simplex3,simplex4,simplex5,simplex6,simplex7,simplex8,simplex9,simplex10,simplex11,simplex12,simplex13,simplex14,simplex15,simplex16,simplex17,simplex18,simplex19,simplex20,simplex21,simplex22,simplex23,simplex24,simplex25,simplex26,simplex27,simplex28,simplex29]

theorem tilted_data : sphereCheck tiltedRow.sphere = true := by decide +kernel

end DistinctCycleLengths.V2K14.Window

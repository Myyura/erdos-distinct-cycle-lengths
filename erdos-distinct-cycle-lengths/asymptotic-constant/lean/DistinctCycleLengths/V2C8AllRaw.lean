module
public import DistinctCycleLengths.V2C8CatalogueCover
import DistinctCycleLengths.V2C8CatalogueSector00
import DistinctCycleLengths.V2C8CatalogueSector01
import DistinctCycleLengths.V2C8CatalogueSector02
import DistinctCycleLengths.V2C8CatalogueSector03
import DistinctCycleLengths.V2C8CatalogueSector04
import DistinctCycleLengths.V2C8CatalogueSector05
import DistinctCycleLengths.V2C8CatalogueSector06
import DistinctCycleLengths.V2C8CatalogueSector07
import DistinctCycleLengths.V2C8CatalogueSector08
import DistinctCycleLengths.V2C8CatalogueSector09
import DistinctCycleLengths.V2C8CatalogueSector10
import DistinctCycleLengths.V2C8CatalogueSector11
import DistinctCycleLengths.V2C8CatalogueSector12
import DistinctCycleLengths.V2C8CatalogueSector13
import DistinctCycleLengths.V2C8CatalogueSector14
import DistinctCycleLengths.V2C8CatalogueSector15
import DistinctCycleLengths.V2C8CatalogueSector16
import DistinctCycleLengths.V2C8CatalogueSector17
import DistinctCycleLengths.V2C8CatalogueSector18
import DistinctCycleLengths.V2C8CatalogueSector19

namespace DistinctCycleLengths.V2C8Raw
public theorem every_row (i : Fin 8000) : Witness (graphAt i.val) := by
  apply all_of_sectors _ i
  intro s
  fin_cases s
  · exact sector00
  · exact sector01
  · exact sector02
  · exact sector03
  · exact sector04
  · exact sector05
  · exact sector06
  · exact sector07
  · exact sector08
  · exact sector09
  · exact sector10
  · exact sector11
  · exact sector12
  · exact sector13
  · exact sector14
  · exact sector15
  · exact sector16
  · exact sector17
  · exact sector18
  · exact sector19

end DistinctCycleLengths.V2C8Raw

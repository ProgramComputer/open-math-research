// Connected components of links compatible with the matching-four-common
// regime. Input is short graph6, normally geng -q -c -d2 -D4 for orders 3
// through 11. Retained graph6 records are streamed to stdout; diagnostics go to
// stderr.
#include "link.hpp"

int main() {
  using namespace incidence;
  std::uint64_t input = 0, retained = 0;
  std::string record;
  try {
    while (std::getline(std::cin, record)) {
      if (!record.empty() && record.back() == '\r')
        record.pop_back();
      if (record.empty() || record == ">>graph6<<")
        continue;
      ++input;
      Graph graph = Graph::from_graph6(record);
      if (!graph.matching_cone() || full_component_reduction(graph, 0) ||
          augmented_full_component_reduction(graph))
        continue;
      ++retained;
      std::cout << record << '\n';
    }
    if (std::cin.bad())
      throw std::runtime_error("input read failed");
  } catch (const std::exception &error) {
    std::cerr << "component-catalogue: " << error.what() << '\n';
    return 1;
  }
  std::cerr << "input " << input << " retained " << retained << '\n';
}

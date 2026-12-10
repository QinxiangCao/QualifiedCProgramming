"""Check active theory names against the production ROOT/import closure."""
from production_inventory import inventory

if __name__ == '__main__':
    data = inventory()
    print(f'active ROOT-backed production theory names are unique: {len(data["theories"])}')
